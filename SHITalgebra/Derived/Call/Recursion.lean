import SHITalgebra.Core.Owner.Binding

/-! 无资源参数、无资源返回的相互递归。局部槽按调用帧隔离。
检查时只查看调用后的代码；执行时压入被调用者，保留调用者的继续位置。 -/
namespace SHITalgebra.Owner.Recursion

inductive Code (n : Nat) where
  | ret
  | op (i : Instr) (rest : Code n)
  | call (target : Fin n) (rest : Code n)
  | branch (yes no : Code n)

abbrev Group (n : Nat) := Fin n → Code n
variable {n : Nat} {g : Group n}

-- 所有入口共用空到空的契约。目标由 Fin n 保证在本组内。
def accepts (e : Env) (t : Table) : Code n → Bool
  | .ret => true
  | .op i k => (evalWith Table.step e t [i]).any fun (next,u) => accepts next u k
  | .call _ k => accepts e t k
  | .branch left right => accepts e t left && accepts e t right

def checkGroup (g : Group n) : Bool :=
  (List.finRange n).all fun j => accepts empty {} (g j)

structure Activation (n : Nat) where
  code : Code n
  env : Env := empty
  heap : Heap := {}
  locals : List Name := []

abbrev Stack (n : Nat) := List (Activation n)

def finish (a : Activation n) :=
  evalWith Heap.step a.env a.heap (cleanup a.env a.locals)

-- 每步消耗一个调度位，仅 branch 使用其值。空栈已正常返回。
def tick (g : Group n) (choice : Bool) : Stack n → Option (Stack n)
  | [] => some []
  | a :: tail =>
    match a.code with
    | .ret => (finish a).map fun _ => tail
    | .op i k => do
      let (env,heap) ← evalWith Heap.step a.env a.heap [i]
      return ⟨k,env,heap,bindings [i] ++ a.locals⟩ :: tail
    | .call j k => some ({code := g j} :: {a with code := k} :: tail)
    | .branch yes no => some ({a with code := if choice then yes else no} :: tail)

def runSteps (g : Group n) (s : Stack n) (choices : List Bool) :=
  choices.foldlM (fun stack bit => tick g bit stack) s

structure Valid (a : Activation n) : Prop where
  safe : NoFuture a.heap
  owns : OwnOK a.env (project a.heap)
  covers : ∀ x s, a.env x = some s → x ∈ a.locals
  rest : accepts a.env (project a.heap) a.code = true

def StackOK (s : Stack n) := ∀ a ∈ s, Valid a

theorem entry (checked : checkGroup g = true) (j : Fin n) :
    Valid ({code := g j} : Activation n) := by
  simp [checkGroup] at checked
  refine ⟨?_,empty_ok,?_,checked j⟩
  · intro a r k h
    cases h
  · simp [empty]

-- 弹栈前真正执行清理，并证明本帧没有残留。调用者的状态完全不变。
theorem return_clean {a : Activation n} (ok : Valid a) (ret : a.code = .ret)
    (g : Group n) (bit : Bool) (tail : Stack n) :
    (∃ e h, finish a = some (e,h) ∧ Exit a.locals a.env a.heap e h ∧
      (∀ s, h.data s = none)) ∧ tick g bit (a :: tail) = some tail := by
  obtain ⟨e,h,_,ran,spec,owns,_⟩ := cleanup_spec a.locals ok.safe ok.owns
  change finish a = some (e,h) at ran
  exact ⟨⟨e,h,ran,spec,spec.empty owns ok.covers⟩,by simp [tick,ret,ran]⟩

private theorem cons_ok {a : Activation n} {s : Stack n} (head : Valid a) (tail : StackOK s) :
    StackOK (a :: s) := by
  intro b h
  rcases List.mem_cons.mp h with rfl | h
  · exact head
  · exact tail b h

theorem step_safe {s : Stack n} (checked : checkGroup g = true)
    (ok : StackOK s) (bit : Bool) :
    ∃ next, tick g bit s = some next ∧ StackOK next := by
  cases s with
  | nil => exact ⟨[],rfl,ok⟩
  | cons a tail =>
    have head := ok a (by simp)
    have rest : StackOK tail := fun b h => ok b (List.mem_cons_of_mem _ h)
    have code := head.rest
    cases h : a.code with
    | ret => exact ⟨tail,(return_clean head h g bit tail).2,rest⟩
    | call j k =>
      rw [h,accepts] at code
      exact ⟨{code := g j} :: {a with code := k} :: tail,by simp [tick,h],
        cons_ok (entry checked j) (cons_ok ⟨head.safe,head.owns,head.covers,code⟩ rest)⟩
    | branch yes no =>
      rw [h,accepts,Bool.and_eq_true] at code
      refine ⟨{a with code := if bit then yes else no} :: tail,by simp [tick,h],
        cons_ok ⟨head.safe,head.owns,head.covers,?_⟩ rest⟩
      cases bit
      · exact code.2
      · exact code.1
    | op i k =>
      rw [h,accepts] at code
      cases st : evalWith Table.step a.env (project a.heap) [i] with
      | none => simp [st] at code
      | some pair =>
        obtain ⟨e,t⟩ := pair
        simp [st] at code
        obtain ⟨owns,heap,ran,proj,safe⟩ := sound head.safe head.owns st
        subst t
        refine ⟨⟨k,e,heap,bindings [i] ++ a.locals⟩ :: tail,by simp [tick,h,ran],
          cons_ok ⟨safe,owns,?_,code⟩ rest⟩
        intro x slot bound
        unfold evalWith at st
        obtain ⟨⟨_,ops⟩,lo,next⟩ := Option.bind_eq_some_iff.mp st
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
        cases eq
        exact List.mem_append.mpr ((binding_origin lo bound).imp_right (head.covers x slot))

theorem prefix_safe {s : Stack n} (checked : checkGroup g = true)
    (ok : StackOK s) (bits : List Bool) :
    ∃ last, runSteps g s bits = some last ∧ StackOK last := by
  induction bits generalizing s with
  | nil => exact ⟨s,rfl,ok⟩
  | cons bit bits ih =>
    obtain ⟨next,ran,valid⟩ := step_safe checked ok bit
    obtain ⟨last,steps,final⟩ := ih valid
    exact ⟨last,by simpa [runSteps,ran] using steps,final⟩

theorem group_sound (checked : checkGroup g = true) (j : Fin n) (bits : List Bool) :
    ∃ last, runSteps g [{code := g j}] bits = some last ∧ StackOK last := by
  exact prefix_safe checked (cons_ok (entry checked j) (by simp [StackOK])) bits

end SHITalgebra.Owner.Recursion
