import SHITalgebra.Derived.Call.Recursion

/-! 相互递归的一份整槽参数。源码名 0 留给参数，其余名字仍属于局部帧。
参数有独立的名字空间，深度 0 表示外部调用者，深度 d 表示第 d 帧。
检查器只需核对读写权限。参考执行在帧边界真正执行 move。 -/
namespace SHITalgebra.Owner.RecursiveArg
open Recursion (Code Group Activation Stack)

structure Arg where
  env : Env
  heap : Heap

-- 参数表只描述本次传入的槽。世代和载荷不进入静态检查。
structure Held (a : Arg) (d : Nat) (slot : Slot) (generation : Nat) : Prop where
  owns : OwnOK a.env (project a.heap)
  safe : NoFuture a.heap
  atDepth : a.env d = some slot
  alone : ∀ x, x ≠ d → a.env x = none
  epoch : a.heap.epoch slot = generation

def exec (a : Arg) (i : Instr) : Option Arg := do
  let (env,heap) ← evalWith Heap.step a.env a.heap [i]
  return ⟨env,heap⟩

variable {a : Arg} {d r s gen n : Nat}

theorem handoff (ok : Held a d s gen) (ne : r ≠ d) :
    ∃ b, exec a (.move d r) = some b ∧ Held b r s gen ∧
      b.heap = a.heap ∧ b.env d = none ∧
      (∀ v, exec b (.write d v) = none) ∧ exec b (.read d) = none ∧
      exec b (.free d) = none := by
  have dst := ok.alone r ne
  obtain ⟨_,owns,gone,arrived,other⟩ := move_spec ok.owns ok.atDepth dst
  let b : Arg := ⟨transfer a.env d r,a.heap⟩
  refine ⟨b,?_,⟨owns,ok.safe,arrived,?_,ok.epoch⟩,rfl,gone,?_⟩
  · simp [exec,move_unchanged Heap.step a.heap ok.atDepth dst,b]
  · intro x diff
    by_cases eq : x = d
    · subst x; exact gone
    exact (other x eq diff).trans (ok.alone x eq)
  · change b.env d = none at gone
    simp [exec,evalWith,lower,resolve,gone]

theorem live (ok : Held a d s gen) : ∃ v, a.heap.data s = some v :=
  Option.isSome_iff_exists.mp ((ok.owns.cover s).mpr ⟨d,ok.atDepth⟩)

theorem read (ok : Held a d s gen) :
    ∃ b, exec a (.read d) = some b ∧ Held b d s gen ∧
      some b.heap.acc = a.heap.data s ∧ b.heap.data = a.heap.data := by
  obtain ⟨v,src⟩ := live ok
  refine ⟨⟨a.env,{a.heap with acc := v}⟩,?_,⟨ok.owns,ok.safe,ok.atDepth,ok.alone,ok.epoch⟩,src.symm,rfl⟩
  simp [exec,evalWith,lower,resolve,ok.atDepth,execute,Heap.step,Heap.lookup,src,Heap.applyAt]

theorem write (ok : Held a d s gen) (v : Nat) :
    ∃ b, exec a (.write d v) = some b ∧ Held b d s gen ∧ b.heap.data s = some v := by
  obtain ⟨old,src⟩ := live ok
  let h := {a.heap with data := put a.heap.data s (some v)}
  have proj : project h = project a.heap := by
    have same : (fun x => (h.data x).isSome) = (fun x => (a.heap.data x).isSome) := by
      funext x
      by_cases eq : x = s <;> simp [h,put,eq,src]
    unfold project
    rw [same]
    rfl
  refine ⟨⟨a.env,h⟩,?_,⟨?_,ok.safe,ok.atDepth,ok.alone,ok.epoch⟩,by simp [h,put]⟩
  · simp [exec,evalWith,lower,resolve,ok.atDepth,execute,Heap.step,Heap.lookup,src,Heap.applyAt,h]
  · change OwnOK a.env (project h)
    rw [proj]
    exact ok.owns

-- 原始指令中的 0 是形参，并非局部槽号。禁止把它释放重建或移作局部名。
inductive Access where
  | read | write (v : Nat) | frame | denied

def classify : Instr → Access
  | .read 0 => .read
  | .write 0 v => .write v
  | .create 0 _ _ | .free 0 | .move 0 _ | .move _ 0 => .denied
  | _ => .frame

def localCode : Code n → Code n
  | .ret => .ret
  | .call j k => .call j (localCode k)
  | .branch l r => .branch (localCode l) (localCode r)
  | .op i k => match classify i with
    | .frame => .op i (localCode k)
    | _ => localCode k

def permitted : Code n → Bool
  | .ret => true
  | .call _ k => permitted k
  | .branch l r => permitted l && permitted r
  | .op i k => match classify i with
    | .denied => false
    | _ => permitted k

def localGroup (g : Group n) : Group n := fun j => localCode (g j)

def checkGroup (g : Group n) : Bool :=
  Recursion.checkGroup (localGroup g) && (List.finRange n).all fun j => permitted (g j)

def localFrame (f : Activation n) : Activation n := {f with code := localCode f.code}

structure State (n : Nat) where
  stack : Stack n
  arg : Arg

def Ready (f : Activation n) : Prop := Recursion.Valid (localFrame f) ∧ permitted f.code = true

def Valid (st : State n) (s gen : Nat) : Prop :=
  Held st.arg st.stack.length s gen ∧ ∀ f ∈ st.stack, Ready f

def start (g : Group n) (j : Fin n) (arg : Arg) : Option (State n) := do
  let next ← exec arg (.move 0 1)
  return ⟨[{code := g j}],next⟩

def tick (g : Group n) (bit : Bool) (st : State n) : Option (State n) :=
  match st.stack with
  | [] => some st
  | f :: tail =>
    let depth := tail.length + 1
    match f.code with
    | .ret => do
      let _ ← Recursion.finish f
      let next ← exec st.arg (.move depth tail.length)
      return ⟨tail,next⟩
    | .call j k => do
      let next ← exec st.arg (.move depth (depth + 1))
      return ⟨{code := g j} :: {f with code := k} :: tail,next⟩
    | .branch yes no => some ⟨{f with code := if bit then yes else no} :: tail,st.arg⟩
    | .op i k =>
      let rest := {f with code := k} :: tail
      match classify i with
      | .read => (exec st.arg (.read depth)).map fun b => ⟨rest,b⟩
      | .write v => (exec st.arg (.write depth v)).map fun b => ⟨rest,b⟩
      | .frame => do
        let (env,heap) ← evalWith Heap.step f.env f.heap [i]
        return ⟨⟨k,env,heap,bindings [i] ++ f.locals⟩ :: tail,st.arg⟩
      | .denied => none

variable {g : Group n} {st : State n}

private theorem entered (checked : checkGroup g = true) (j : Fin n) :
    Ready ({code := g j} : Activation n) := by
  obtain ⟨locals,allowed⟩ := Bool.and_eq_true_iff.mp checked
  simp at allowed
  exact ⟨Recursion.entry locals j,allowed j⟩

private theorem push {f : Activation n} {tail : Stack n} (head : Ready f)
    (rest : ∀ t ∈ tail, Ready t) : ∀ t ∈ f :: tail, Ready t := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact head
  · exact rest t mem

theorem started (checked : checkGroup g = true) (j : Fin n) (ok : Held a 0 s gen) :
    ∃ first, start g j a = some first ∧ Valid first s gen ∧ first.arg.heap = a.heap ∧
      first.arg.env 0 = none := by
  obtain ⟨b,ran,valid,same,gone,_⟩ := handoff (r := 1) ok (by decide)
  exact ⟨⟨[{code := g j}],b⟩,by simp [start,ran],⟨valid,push (entered checked j) (by simp)⟩,same,gone⟩

-- 局部指令投影为原模型的一步，沿用独立栈帧的执行和所有权证明。
private theorem local_step {f : Activation n} {i : Instr} {k : Code n}
    (checked : checkGroup g = true) (head : Ready f) (op : f.code = .op i k)
    (kind : classify i = .frame) :
    ∃ e h, evalWith Heap.step f.env f.heap [i] = some (e,h) ∧
      Ready ⟨k,e,h,bindings [i] ++ f.locals⟩ := by
  have ok : Recursion.StackOK [localFrame f] := by
    intro t mem
    simp only [List.mem_singleton] at mem
    exact mem.symm ▸ head.1
  obtain ⟨next,ran,valid⟩ := Recursion.step_safe (Bool.and_eq_true_iff.mp checked).1 ok false
  cases stp : evalWith Heap.step f.env f.heap [i] with
  | none => simp [Recursion.tick,localFrame,op,localCode,kind,stp] at ran
  | some pair =>
    obtain ⟨e,h⟩ := pair
    simp [Recursion.tick,localFrame,op,localCode,kind,stp] at ran
    subst next
    have allowed := head.2
    simp [op,permitted,kind] at allowed
    exact ⟨e,h,rfl,valid _ (List.mem_cons_self ..),allowed⟩

-- 每一步后该槽应保留什么值，只由写入形参的指令改变。
def expected (st : State n) (s : Slot) : Option Nat :=
  match st.stack with
  | [] => st.arg.heap.data s
  | f :: _ => match f.code with
    | .op i _ => match classify i with
      | .write v => some v
      | _ => st.arg.heap.data s
    | _ => st.arg.heap.data s

theorem step_safe (checked : checkGroup g = true) (ok : Valid st s gen) (bit : Bool) :
    ∃ next, tick g bit st = some next ∧ Valid next s gen ∧ next.arg.heap.data s = expected st s := by
  obtain ⟨stack,arg⟩ := st
  cases stack with
  | nil => exact ⟨_,rfl,ok,rfl⟩
  | cons f tail =>
    obtain ⟨held,frames⟩ := ok
    change Held arg (tail.length + 1) s gen at held
    change ∀ t ∈ f :: tail, Ready t at frames
    have head := frames f (by simp)
    have rest : ∀ t ∈ tail, Ready t := fun t h => frames t (List.mem_cons_of_mem _ h)
    obtain ⟨⟨safe,owns,covers,code⟩,allowed⟩ := head
    change Recursion.accepts f.env (project f.heap) (localCode f.code) = true at code
    cases h : f.code with
    | ret =>
      have done : (localFrame f).code = .ret := by simp [localFrame,h,localCode]
      obtain ⟨⟨_,_,ran,_⟩,_⟩ := Recursion.return_clean (frames f (by simp)).1 done g bit tail
      change Recursion.finish f = _ at ran
      obtain ⟨b,back,valid,same,_⟩ := handoff (r := tail.length) held (by omega)
      exact ⟨⟨tail,b⟩,by simp [tick,h,ran,back],⟨valid,rest⟩,by simp [expected,h,same]⟩
    | call j k =>
      simp only [h,localCode,Recursion.accepts] at code
      simp only [h,permitted] at allowed
      obtain ⟨b,pass,valid,same,_⟩ := handoff (r := tail.length + 1 + 1) held (by omega)
      have resume : Ready {f with code := k} := ⟨⟨safe,owns,covers,code⟩,allowed⟩
      exact ⟨⟨{code := g j} :: {f with code := k} :: tail,b⟩,by simp [tick,h,pass],
        ⟨valid,push (entered checked j) (push resume rest)⟩,by simp [expected,h,same]⟩
    | branch yes no =>
      simp only [h,localCode,Recursion.accepts,Bool.and_eq_true] at code
      simp only [h,permitted,Bool.and_eq_true] at allowed
      have chosen : Ready {f with code := if bit then yes else no} := by
        cases bit
        · exact ⟨⟨safe,owns,covers,code.2⟩,allowed.2⟩
        · exact ⟨⟨safe,owns,covers,code.1⟩,allowed.1⟩
      exact ⟨⟨{f with code := if bit then yes else no} :: tail,arg⟩,by simp [tick,h],
          ⟨held,push chosen rest⟩,by simp [expected,h]⟩
    | op i k =>
      cases kind : classify i with
      | denied => simp [h,permitted,kind] at allowed
      | frame =>
        obtain ⟨e,u,ran,valid⟩ := local_step checked (frames f (by simp)) h kind
        exact ⟨⟨⟨k,e,u,bindings [i] ++ f.locals⟩ :: tail,arg⟩,
          by simp [tick,h,kind,ran],⟨held,push valid rest⟩,by simp [expected,h,kind]⟩
      | read =>
        simp only [h,localCode,kind] at code
        simp only [h,permitted,kind] at allowed
        have resume : Ready {f with code := k} := ⟨⟨safe,owns,covers,code⟩,allowed⟩
        obtain ⟨b,ran,valid,_,data⟩ := read held
        exact ⟨⟨{f with code := k} :: tail,b⟩,by simp [tick,h,kind,ran],
          ⟨valid,push resume rest⟩,by simp [expected,h,kind,data]⟩
      | write v =>
        simp only [h,localCode,kind] at code
        simp only [h,permitted,kind] at allowed
        have resume : Ready {f with code := k} := ⟨⟨safe,owns,covers,code⟩,allowed⟩
        obtain ⟨b,ran,valid,data⟩ := write held v
        exact ⟨⟨{f with code := k} :: tail,b⟩,by simp [tick,h,kind,ran],
          ⟨valid,push resume rest⟩,by simp [expected,h,kind,data]⟩

def runSteps (g : Group n) (st : State n) (choices : List Bool) :=
  choices.foldlM (fun current bit => tick g bit current) st

def run (g : Group n) (j : Fin n) (a : Arg) (choices : List Bool) := do
  let first ← start g j a
  runSteps g first choices

theorem prefix_safe (checked : checkGroup g = true) (ok : Valid st s gen) (bits : List Bool) :
    ∃ last, runSteps g st bits = some last ∧ Valid last s gen := by
  induction bits generalizing st with
  | nil => exact ⟨st,rfl,ok⟩
  | cons bit bits ih =>
    obtain ⟨next,ran,valid,_⟩ := step_safe checked ok bit
    obtain ⟨last,steps,final⟩ := ih valid
    exact ⟨last,by simpa [runSteps,ran] using steps,final⟩

-- 任意前缀上，所有挂起帧及外部调用者都不能再用旧名操作。
theorem suspended (ok : Valid st s gen) (x : Name) (old : x < st.stack.length) (v : Nat) :
    exec st.arg (.read x) = none ∧ exec st.arg (.write x v) = none ∧
    exec st.arg (.free x) = none ∧ exec st.arg (.move x 0) = none := by
  simp [exec,evalWith,lower,resolve,ok.1.alone x (Nat.ne_of_lt old)]

theorem group_sound (checked : checkGroup g = true) (j : Fin n)
    (ok : Held a 0 s gen) (bits : List Bool) :
    ∃ last, run g j a bits = some last ∧ Valid last s gen ∧
      (last.stack = [] → last.arg.env = a.env ∧ last.arg.heap.epoch s = gen ∧
        ∃ v, last.arg.heap.data s = some v) := by
  obtain ⟨first,startedAt,valid,_⟩ := started checked j ok
  obtain ⟨last,ran,final⟩ := prefix_safe checked valid bits
  refine ⟨last,by simp [run,startedAt,ran],final,?_⟩
  intro done
  have held := final.1
  rw [done,List.length_nil] at held
  refine ⟨?_,held.epoch,live held⟩
  funext x
  by_cases eq : x = 0
  · subst x; exact held.atDepth.trans ok.atDepth.symm
  exact (held.alone x eq).trans (ok.alone x eq).symm

-- 任意深度返回的这一步都原样移交当前堆，不能从挂起帧恢复旧载荷。
theorem returned {f : Activation n} {tail : Stack n}
    (ok : Valid ⟨f :: tail,a⟩ s gen) (ret : f.code = .ret) (g : Group n) (bit : Bool) :
    ∃ b, tick g bit ⟨f :: tail,a⟩ = some ⟨tail,b⟩ ∧ b.heap = a.heap ∧
      Held b tail.length s gen ∧ b.env (tail.length + 1) = none ∧
      ∃ e h, Recursion.finish f = some (e,h) ∧ ∀ slot, h.data slot = none := by
  have head := ok.2 f (by simp)
  have done : (localFrame f).code = .ret := by simp [localFrame,ret,localCode]
  obtain ⟨⟨e,h,ran,_,emptyHeap⟩,_⟩ := Recursion.return_clean head.1 done g bit tail
  change Recursion.finish f = _ at ran
  obtain ⟨b,back,valid,same,gone,_⟩ :=
    handoff (r := tail.length) ok.1 (by simp)
  change exec a (.move (tail.length + 1) tail.length) = some b at back
  exact ⟨b,by simp [tick,ret,ran,back],same,valid,gone,e,h,ran,emptyHeap⟩

end SHITalgebra.Owner.RecursiveArg
