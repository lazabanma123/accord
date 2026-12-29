import SHITalgebra.Core.Owner.Scalar

/-! 私有 u32 的单槽词法借用。块内只改一个根槽，加法可以读取其他活槽。
参考语义按名字解析到根槽，目标只为根槽引入一个临时单元。 -/
namespace SHITalgebra.LocalLoan
open Owner.Borrow Scalar

inductive Act where
  | read
  | set (n : Fin limit)
  | double
  | addFrom (src : Slot)

def Act.mode : Act → Mode
  | .read => .shared
  | .set _ | .double | .addFrom _ => .excl

-- 已解析的外部操作数必须独立于当前根。对借用值自身求和用 double。
def Act.inputOK (t : Table) (x : Slot) : Act → Bool
  | .addFrom b => t.live b && b != x
  | _ => true

abbrev Access := Owner.Name × Act

def owners (t : Table) : Owner.Env := fun x => if t.live x then some x else none

def allowed (l : Loans) (x : Slot) (i : Access) : Bool :=
  l.root i.1 == x && (l.gate x).allows x i.1 i.2.mode

def Act.atSlot (x : Slot) : Act → Cmd
  | .read => .read x
  | .set n => .write x (.lit n)
  | .double => .write x (.add x x)
  | .addFrom b => .write x (.add x b)

-- 在检查阶段解析所有名字。借用名只在这一次 enter 内可见。
def resolve (t : Table) (m : Mode) (x y : Owner.Name) (body : List Access) :
    Option (List Cmd) := do
  let inner ← enter {} (owners t) m x y
  guard (body.all fun i => allowed inner x i && i.2.inputOK t x)
  return body.map fun (z,a) => a.atSlot (inner.root z)

variable {t u : Table} {m : Mode} {x y : Owner.Name} {body : List Access} {code : List Cmd}

theorem resolved (pass : resolve t m x y body = some code) :
    t.live x = true ∧ t.live y = false ∧
    code = body.map (fun i => i.2.atSlot x) ∧
    ∀ i ∈ body, (i.1 = y ∨ (m = .shared ∧ i.1 = x)) ∧
      (m = .shared → i.2.mode = .shared) ∧ i.2.inputOK t x := by
  obtain ⟨inner,loan,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨s,src⟩,dst,_,_,eq⟩ := enter_iff.mp loan
  have live : t.live x = true := by
    cases e : t.live x <;> simp [owners,Loans.root,e] at src ⊢
  have vacant : t.live y = false := by simpa [owners] using dst
  have yes : (body.all fun i => allowed inner x i && i.2.inputOK t x) = true := by
    cases e : body.all (fun i => allowed inner x i && i.2.inputOK t x) <;>
      simp [guard,e,failure] at rest ⊢
  have valid (i) (mem : i ∈ body) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes i mem)
  have access (i) (mem : i ∈ body) := Bool.and_eq_true_iff.mp (valid i mem).1
  refine ⟨live,vacant,?_,?_⟩
  · simp [guard,yes] at rest
    subst code
    apply List.map_congr_left
    rintro ⟨z,a⟩ mem
    have root : inner.root z = x := eq_of_beq (access (z,a) mem).1
    simp [root]
  · intro i mem
    have gate := (access i mem).2
    have input := (valid i mem).2
    subst inner
    cases m <;> simp [Loans.extend,Loans.root,Gate.allows,put,input] at gate ⊢
    · exact ⟨gate.2,gate.1⟩
    · exact gate

theorem check_acts {acts : List Act} (live : t.live x = true)
    (inputs : ∀ a ∈ acts, a.inputOK t x = true) :
    Scalar.check {} t (acts.map (Act.atSlot x)) = some t := by
  induction acts with
  | nil => rfl
  | cons i rest ih =>
    have valid := inputs i List.mem_cons_self
    have step : checkStep {} t (i.atSlot x) = some t := by
      cases i <;> simp [Act.inputOK] at valid <;>
        simp [Act.atSlot,checkStep,eligible,Loans.available,Gate.openOwner,
        Cmd.rhs,Expr.inputs,Cmd.op,Table.step,Table.lookup,Table.applyAt,live]
      exact valid.1
    simpa [Scalar.check,step] using ih (fun a ha => inputs a (List.mem_cons_of_mem _ ha))

private theorem inputs_ok (pass : resolve t m x y body = some code) :
    ∀ a ∈ body.map Prod.snd, a.inputOK t x = true := by
  intro a mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
  exact ((resolved pass).2.2.2 i inside).2.2

theorem checked (pass : resolve t m x y body = some code) :
    Scalar.check {} t code = some t := by
  rw [(resolved pass).2.2.1]
  simpa [List.map_map,Function.comp_def] using check_acts (resolved pass).1 (inputs_ok pass)

-- 每次进入都从当前值新建临时单元。读数沿该段传递，退出只写回根槽与读数。
structure Cell where
  value : Nat
  acc : Nat

def runCell (outer : Slot → Nat) : List Act → Cell → Except Fault Cell
  | [], c => .ok c
  | .read :: rest, c => runCell outer rest {c with acc := c.value}
  | .set n :: rest, c => runCell outer rest {c with value := n.val}
  | .double :: rest, c =>
    if c.value + c.value < limit then runCell outer rest {c with value := c.value + c.value}
    else .error .overflow
  | .addFrom b :: rest, c =>
    if c.value + outer b < limit then runCell outer rest {c with value := c.value + outer b}
    else .error .overflow

def restore (v : Values) (x : Slot) (c : Cell) : Values :=
  ⟨put v.data x c.value,c.acc⟩

def withCell (v : Values) (x : Slot) (acts : List Act) : Except Fault Values :=
  (runCell v.data acts ⟨v.data x,v.acc⟩).map (restore v x)

theorem input_distinct {b z : Owner.Name} (pass : resolve t m x y body = some code)
    (mem : (z,Act.addFrom b) ∈ body) :
    m = .excl ∧ z = y ∧ t.live b = true ∧ b ≠ x ∧ b ≠ y := by
  obtain ⟨_,dead,_,access⟩ := resolved pass
  obtain ⟨who,mode,input⟩ := access _ mem
  have valid : t.live b = true ∧ b ≠ x := by simpa [Act.inputOK] using input
  have ne : b ≠ y := by rintro rfl; simp [dead] at valid
  cases m with
  | shared => cases mode rfl
  | excl => exact ⟨rfl,by simpa using who,valid.1,valid.2,ne⟩

-- 根槽在块内可多次改变，但其他槽的读数始终等于入口值。
theorem stable_input (v : Values) (c : Cell) {b : Slot} (ne : b ≠ x) :
    (restore v x c).data b = v.data b := by simp [restore,put,ne]

private theorem overwrite (f : Slot → Nat) (s a b : Nat) :
    put (put f s a) s b = put f s b := by
  funext z
  by_cases eq : z = s <;> simp [put,eq]

private theorem local_eq (v : Values) (s : Slot) (acts : List Act) (c : Cell)
    (inputs : ∀ a ∈ acts, a.inputOK t s = true) :
    (runCell v.data acts c).map (restore v s) =
      Scalar.erase (acts.map (Act.atSlot s)) (restore v s c) := by
  induction acts generalizing c with
  | nil => rfl
  | cons a rest ih =>
    have root : (restore v s c).data s = c.value := by simp [restore,put]
    have valid := inputs a List.mem_cons_self
    specialize ih (inputs := fun b mem => inputs b (List.mem_cons_of_mem _ mem))
    cases a with
    | read =>
      rw [runCell,ih,List.map_cons,Act.atSlot,Scalar.erase,root]
      rfl
    | set n =>
      rw [runCell,ih]
      simp [Act.atSlot,Scalar.erase,assign,Expr.eval,Bind.bind,Except.bind,
        Pure.pure,Except.pure,restore,overwrite]
    | double =>
      rw [runCell]
      split
      · rename_i fit
        rw [ih]
        simp only [List.map_cons,Act.atSlot,Scalar.erase,assign,Expr.eval,root,fit,↓reduceIte]
        simp [Bind.bind,Except.bind,Pure.pure,Except.pure,restore,overwrite]
      · rename_i overflow
        simp only [List.map_cons,Act.atSlot,Scalar.erase,assign,Expr.eval,root,
          show (c.value + c.value < limit) = False from eq_false overflow,↓reduceIte]
        rfl
    | addFrom b =>
      have ne : b ≠ s := (Bool.and_eq_true_iff.mp valid).2 |> bne_iff_ne.mp
      have same := stable_input v c ne
      rw [runCell]
      split
      · rename_i fit
        rw [ih]
        simp only [List.map_cons,Act.atSlot,Scalar.erase,assign,Expr.eval,root,same,fit,↓reduceIte]
        simp [Bind.bind,Except.bind,Pure.pure,Except.pure,restore,overwrite]
      · rename_i overflow
        simp only [List.map_cons,Act.atSlot,Scalar.erase,assign,Expr.eval,root,same,
          show (c.value + v.data b < limit) = False from eq_false overflow,↓reduceIte]
        rfl

theorem acts_eq {acts : List Act} (valid : ∀ a ∈ acts, a.inputOK t x = true) (v : Values) :
    withCell v x acts = Scalar.erase (acts.map (Act.atSlot x)) v := by
  have same : restore v x ⟨v.data x,v.acc⟩ = v := by
    have e : put v.data x (v.data x) = v.data := by
      funext z
      by_cases eq : z = x <;> simp [put,eq]
    simp [restore,e]
  rw [withCell,local_eq _ _ _ _ valid,same]

theorem cell_eq (pass : resolve t m x y body = some code) (v : Values) :
    withCell v x (body.map Prod.snd) = Scalar.erase code v := by
  rw [acts_eq (inputs_ok pass),(resolved pass).2.2.1,List.map_map]
  rfl

theorem writeback {v w : Values} {acts : List Act} (pass : withCell v x acts = .ok w) :
    ∃ last, runCell v.data acts ⟨v.data x,v.acc⟩ = .ok last ∧
      w.data x = last.value ∧ w.acc = last.acc ∧ ∀ z, z ≠ x → w.data z = v.data z := by
  unfold withCell at pass
  cases run : runCell v.data acts ⟨v.data x,v.acc⟩ with
  | error e => rw [run] at pass; cases pass
  | ok c =>
    rw [run] at pass
    cases pass
    exact ⟨c,rfl,by simp [restore,put],rfl,fun z ne => by simp [restore,put,ne]⟩

private theorem reads_only (outer : Slot → Nat) {acts : List Act} (only : ∀ a ∈ acts, a.mode = .shared)
    (c : Cell) : ∃ d, runCell outer acts c = .ok d ∧ d.value = c.value := by
  induction acts generalizing c with
  | nil => exact ⟨c,rfl,rfl⟩
  | cons a rest ih =>
    have m := only a List.mem_cons_self
    have tail : ∀ b ∈ rest, b.mode = .shared :=
      fun b mem => only b (List.mem_cons_of_mem _ mem)
    cases a with
    | read => exact ih tail ⟨c.value,c.value⟩
    | set | double | addFrom => contradiction

theorem shared (pass : resolve t .shared x y body = some code) (v : Values) :
    ∃ w, withCell v x (body.map Prod.snd) = .ok w ∧ w.data = v.data := by
  have only : ∀ a ∈ body.map Prod.snd, a.mode = .shared := by
    intro a mem
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
    exact ((resolved pass).2.2.2 i inside).2.1 rfl
  obtain ⟨d,ran,same⟩ := reads_only v.data only ⟨v.data x,v.acc⟩
  refine ⟨restore v x d,by rw [withCell,ran]; rfl,?_⟩
  funext z
  by_cases eq : z = x <;> simp [restore,put,eq,same]

theorem bad_input {b z : Owner.Name} (mem : (z,Act.addFrom b) ∈ body)
    (bad : b = x ∨ b = y ∨ t.live b = false) : resolve t m x y body = none := by
  cases pass : resolve t m x y body with
  | none => rfl
  | some code =>
    obtain ⟨_,_,live,root,binder⟩ := input_distinct pass mem
    rcases bad with eq | eq | dead
    · exact (root eq).elim
    · exact (binder eq).elim
    · simp [dead] at live

theorem input_preserved {b z : Owner.Name} {v w : Values}
    (pass : resolve t m x y body = some code) (mem : (z,Act.addFrom b) ∈ body)
    (ran : withCell v x (body.map Prod.snd) = .ok w) :
    t.live b = true ∧ w.data b = v.data b := by
  obtain ⟨_,_,live,ne,_⟩ := input_distinct pass mem
  obtain ⟨_,_,_,_,other⟩ := writeback ran
  exact ⟨live,other b ne⟩

-- 只有一个块可见临时单元。拼接后续块时，只传递外层的表和数值。
inductive Block where
  | plain (xs : List Cmd)
  | loan (kind : Mode) (owner binder : Owner.Name) (body : List Access)

def plan (t : Table) : Block → Option (List Cmd × Table)
  | .plain xs => (Scalar.check {} t xs).map (xs,·)
  | .loan mode root binder ops => (resolve t mode root binder ops).map (·,t)

def prepare : Table → List Block → Option (List Cmd × Table)
  | t, [] => some ([],t)
  | t, b :: bs => do
    let (head,mid) ← plan t b
    let (tail,out) ← prepare mid bs
    return (head ++ tail,out)

def applyBlock : Block → Values → Except Fault Values
  | .plain xs, v => Scalar.erase (xs.filter Scalar.keep) v
  | .loan _ root _ ops, v => withCell v root (ops.map Prod.snd)

def run : List Block → Values → Except Fault Values
  | [], v => .ok v
  | b :: bs, v => (applyBlock b v).bind (run bs)

-- 借用名在出口无绑定。直接用旧借用名发起下一次借用也不合法。
theorem no_escape (pass : resolve t m x y body = some code) (z : Owner.Name)
    (other : List Access) :
    plan t (.plain [.read y]) = none ∧
    plan t (.plain [.write y (.lit 0)]) = none ∧
    plan t (.loan .shared y z other) = none := by
  have vacant := (resolved pass).2.1
  simp [plan,Scalar.check,checkStep,eligible,Loans.available,Gate.openOwner,Cmd.rhs,
    Expr.inputs,Cmd.op,Table.step,Table.lookup,vacant,resolve,enter,Loans.root,owners]

theorem block_sound {b : Block} (pass : plan t b = some (code,u)) (v : Values) :
    Scalar.check {} t code = some u ∧ applyBlock b v = Scalar.erase code v := by
  cases b with
  | plain xs =>
    obtain ⟨mid,p,eq⟩ := Option.map_eq_some_iff.mp pass
    cases eq
    exact ⟨p,removed _ _⟩
  | loan mode root binder ops =>
    obtain ⟨xs,p,eq⟩ := Option.map_eq_some_iff.mp pass
    cases eq
    exact ⟨checked p,cell_eq p v⟩

private theorem checked_append {xs ys : List Cmd} {mid : Table}
    (first : Scalar.check {} t xs = some mid) (rest : Scalar.check {} mid ys = some u) :
    Scalar.check {} t (xs ++ ys) = some u := by
  induction xs generalizing t with
  | nil => cases first; exact rest
  | cons i xs ih =>
    obtain ⟨v,head,tail⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr ⟨v,head,ih tail⟩

private theorem erase_append (xs ys : List Cmd) (v : Values) :
    Scalar.erase (xs ++ ys) v = (Scalar.erase xs v).bind (Scalar.erase ys) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | read | free => exact ih _
    | create x e | write x e =>
      cases eq : assign x e v <;> simp [Scalar.erase,eq,Except.bind,ih]

variable {bs : List Block}

theorem prepared (pass : prepare t bs = some (code,u)) :
    Scalar.check {} t code = some u ∧ ∀ v, run bs v = Scalar.erase code v := by
  induction bs generalizing t code with
  | nil => cases pass; exact ⟨rfl,fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨⟨xs,mid⟩,head,tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨ys,out⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨typed,same⟩ := ih rest
    refine ⟨checked_append (block_sound head {}).1 typed,?_⟩
    intro v
    rw [run,(block_sound head v).2,funext same,erase_append]

theorem simulation {h : Heap} {v : Values} (wf : NoFuture h) (a : Agree t h v)
    (pass : prepare t bs = some (code,u)) : Same u (source code h) (run bs v) := by
  obtain ⟨typed,same⟩ := prepared pass
  rw [same]
  exact Scalar.simulation wf a typed

def compile (blocks : List Block) : Option (Values → Except Fault Values) :=
  (prepare {} blocks).map fun _ => run blocks

theorem compiled {f : Values → Except Fault Values} (pass : compile bs = some f) :
    ∃ xs out, prepare {} bs = some (xs,out) ∧
      ∀ initial : Slot → Nat, Same out (source xs {}) (f ⟨initial,0⟩) := by
  obtain ⟨⟨xs,out⟩,ok,eq⟩ := Option.map_eq_some_iff.mp pass
  subst f
  refine ⟨xs,out,ok,?_⟩
  intro initial
  rw [(prepared ok).2]
  exact from_empty (prepared ok).1 initial

end SHITalgebra.LocalLoan
