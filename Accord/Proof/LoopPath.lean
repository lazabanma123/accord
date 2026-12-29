import Accord.Proof.ReturnPath

/-! 按目的地组合有限路径。构造只用于证明，实际检查只访问一次循环体。
    none 表示没有前往该目的地的路径，some (.block []) 表示存在空路径。 -/
namespace Accord.Projection
open SHITalgebra

namespace Edge
abbrev Code := Option E.Program

def choice : Code → Code → Code
  | some p, some q => some (.branch p q)
  | none, b => b
  | a, none => a

def both (a b : Code) : Code := E.Program.seq <$> a <*> b

def star (a : Code) : Code :=
  some (.loop (a.getD (.block [])))

def block (ops : List Owner.Instr) : Code := some (.block ops)

-- 条件在每一轮之前执行，结束时也执行一次。break、return 不再重测。
def finalEdge (edge : Option Exit → Code) : Option Exit → Code
  | none => choice (block []) (edge (some .stop))
  | some .returned => edge (some .returned)
  | _ => none

def emit : Projection → Option Exit → Code
  | .block ops, d => if d.isNone then block ops else none
  | .exit e, d => if d == some e then block [] else none
  | .branch a b, d => choice (emit a d) (emit b d)
  | .seq a b, d =>
    let via := both (emit a none) (emit b d)
    if d.isNone then via else choice (emit a d) via
  | .loop test body, d =>
    let back := choice (emit body none) (emit body (some .again))
    let last := finalEdge (emit body) d
    both (star (both (block test) back)) (both (block test) last)

def target (head : Option E.State) (fall : E.State) : Option Exit → E.State
  | none => fall
  | some .returned => Owner.Frame.start
  | _ => head.getD Owner.Frame.start

def Valid (f : E.State) (a : Code) (g : E.State) :=
  ∀ ⦃p⦄, a = some p → E.Member f p g

theorem empty : Valid f none g := by intro p h; contradiction
theorem skip : Valid f (block []) f := by
  intro p h; cases h; exact ⟨.block [],rfl⟩

theorem Valid.alt (x : Valid f a g) (y : Valid f b g) : Valid f (choice a b) g := by
  cases a <;> cases b
  · exact empty
  · exact y
  · exact x
  · intro p h; cases h; exact E.branch_iff.mpr ⟨x rfl,y rfl⟩

theorem Valid.thenDo (x : Valid f a m) (y : Valid m b g) : Valid f (both a b) g := by
  cases a <;> cases b <;> try exact empty
  intro p h; cases h; exact E.seq_iff.mpr ⟨m,x rfl,y rfl⟩

theorem Valid.repeat (x : Valid f a f) : Valid f (star a) f := by
  intro p h; cases h
  apply E.loop_iff.mpr
  refine ⟨rfl,?_⟩
  cases a with
  | none => exact skip (f := f) rfl
  | some _ => exact x rfl

theorem valid (ok : Fits p f h g) (d : Option Exit) :
    Valid f (emit p d) (target h g d) := by
  induction ok generalizing d with
  | block hit =>
    cases d with
    | none => intro q eq; cases eq; exact hit
    | some _ => exact empty
  | ret =>
    cases d with
    | none => exact empty
    | some d => cases d <;> first | exact skip | exact empty
  | @jump e _ _ ne =>
    cases e <;> cases d with
    | none => exact empty
    | some d => cases d <;> first | contradiction | exact skip | exact empty
  | seq _ _ ia ib =>
    have via := (ia none).thenDo (ib d)
    cases d with
    | none => exact via
    | some e => cases e <;> exact (ia _).alt via
  | branch _ _ ia ib => exact (ia d).alt (ib d)
  | @loop f test body head read _ ih =>
    have testOK : Valid f (block test) f := by intro q eq; cases eq; exact read
    have back : Valid f (choice (emit body none) (emit body (some .again))) f :=
      (ih none).alt (ih (some .again))
    rw [emit]
    apply (testOK.thenDo back).repeat.thenDo
    apply testOK.thenDo
    cases d with
    | none => exact skip.alt (ih (some .stop))
    | some d => cases d <;> first | exact ih (some .returned) | exact empty

-- 先保留执行路径的结构，再用 build 的结果把它送入 E.Observe。
inductive Run : E.Program → List Owner.Instr → Prop where
  | block : Run (.block ops) ops
  | seq : Run p xs → Run q ys → Run (.seq p q) (xs ++ ys)
  | left : Run p xs → Run (.branch p q) xs
  | right : Run q xs → Run (.branch p q) xs
  | stop : Run (.loop p) []
  | again : Run p xs → Run (.loop p) ys → Run (.loop p) (xs ++ ys)

theorem Run.seen (r : Run p xs) : Seen p xs := by
  induction r with
  | block => exact Seen.block
  | seq _ _ l r => exact l.seq r
  | left _ ih => exact Seen.branch (.inl ih)
  | right _ ih => exact Seen.branch (.inr ih)
  | stop =>
    intro f g plan pass
    rw [E.build] at pass
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp pass
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    exact .stop
  | again _ _ first rest =>
    intro f g plan pass
    have more := rest pass
    rw [E.build] at pass
    obtain ⟨⟨_,_⟩,step,eq⟩ := Option.bind_eq_some_iff.mp pass
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    exact .again (first step) more

def Has (c : Code) (xs : List Owner.Instr) : Prop := ∃ q, c = some q ∧ Run q xs

theorem Has.left (x : Has a xs) : Has (choice a b) xs := by
  obtain ⟨_,rfl,h⟩ := x
  cases b
  · exact ⟨_,rfl,h⟩
  · exact ⟨_,rfl,.left h⟩

theorem Has.right (x : Has b xs) : Has (choice a b) xs := by
  obtain ⟨_,rfl,h⟩ := x
  cases a
  · exact ⟨_,rfl,h⟩
  · exact ⟨_,rfl,.right h⟩

theorem Has.seq (l : Has a xs) (r : Has b ys) : Has (both a b) (xs ++ ys) := by
  obtain ⟨_,rfl,x⟩ := l
  obtain ⟨_,rfl,y⟩ := r
  exact ⟨_,rfl,.seq x y⟩

theorem Has.block : Has (Edge.block xs) xs := ⟨_,rfl,.block⟩

theorem Has.last (endPath : Has b xs) : Has (both (star a) b) xs := by
  simpa using Has.seq (a := star a) (xs := []) ⟨_,rfl,.stop⟩ endPath

theorem Has.again (first : Has a xs) (more : Has (both (star a) b) ys) :
    Has (both (star a) b) (xs ++ ys) := by
  obtain ⟨_,rfl,x⟩ := first
  cases b with
  | none => obtain ⟨_,eq,_⟩ := more; contradiction
  | some q =>
    obtain ⟨p,eq,y⟩ := more
    cases eq
    cases y with
    | seq loops tail =>
      rw [← List.append_assoc]
      exact ⟨_,rfl,.seq (.again x loops) tail⟩

theorem emitted (path : Path p xs d) : Has (emit p d) xs := by
  induction path with
  | block => exact Has.block
  | exit => rename_i e; cases e <;> exact Has.block
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right
  | @next a xs b ys d _ _ l r =>
    cases d with
    | none => exact l.seq r
    | some _ => exact (l.seq r).right
  | skip _ ih => exact ih.left
  | done =>
    rw [emit]
    apply Has.last
    simp only [finalEdge]
    simpa using Has.seq Has.block (Has.left (x := Has.block (xs := [])))
  | stop _ ih => rw [emit]; exact (Has.block.seq ih.right).last
  | ret _ ih => rw [emit]; exact (Has.block.seq ih).last
  | again dest _ _ first more =>
    rw [emit] at more ⊢
    apply Has.again _ more
    apply Has.block.seq
    rcases dest with rfl | rfl
    · exact first.left
    · exact first.right

end Edge

/-- 同一投影只按目的地生成一个返回程序，独立于循环轮数和所选分支。
    严格 E 检查在证明中完成，解释器无需计算 emit。 -/
theorem routesExits_checked {p : Projection} {q : E.Program} (ok : routesExits p = true)
    (edge : Edge.emit p (some .returned) = some q) :
    (E.check [] (.part (.core q))).isSome = true ∧
      ∃ plan, q.check = some plan ∧ ∀ xs, Path p xs (some .returned) → E.Observe plan xs true := by
  have member := Edge.valid (routesExits_fits ok) (some .returned) edge
  have checked := E.Program.closed_iff.mpr member
  obtain ⟨plan,pass⟩ := Option.isSome_iff_exists.mp checked
  refine ⟨core_checked checked,plan,pass,fun xs path => ?_⟩
  obtain ⟨_,hit,run⟩ := Edge.emitted path
  rw [edge] at hit
  cases hit
  exact run.seen (E.Program.check_iff.mp pass)

theorem exits_closed {p : Projection} {xs} (ok : routesExits p = true)
    (path : Path p xs (some .returned)) :
    Owner.ClosedRun xs := by
  obtain ⟨_,edge,_⟩ := Edge.emitted path
  obtain ⟨_,_,pass,seen⟩ := routesExits_checked ok edge
  exact E.Program.closed pass (seen xs path)

theorem exits_prefix {p : Projection} {xs ys} (ok : routesExits p = true)
    (path : Path p xs (some .returned)) (pre : ys <+: xs) :
    Owner.SafeRun ys := by
  obtain ⟨_,edge,_⟩ := Edge.emitted path
  obtain ⟨_,_,pass,seen⟩ := routesExits_checked ok edge
  exact E.Program.safe_prefix pass (seen xs path) pre

end Accord.Projection
