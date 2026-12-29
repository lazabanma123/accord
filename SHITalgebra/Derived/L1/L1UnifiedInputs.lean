import SHITalgebra.Derived.L1.L1Unified

/-! 容器输入与合法交错只用于具体回放。换成空样本和先父后子的调度，
    静态判定和可用出口保持不变。 -/
namespace SHITalgebra.L1.Unified
open Owner Creation
open Owner.Dispatch (Cases)
open E.Capability (Key)
open Unwind (Handler Piece)
open Loop (EdgesAt KontAt)

def Body.eraseInputs : Body → Body
  | .leave d => .leave d
  | .step es b => .step es b.eraseInputs
  | .direct site b => .direct site b.eraseInputs
  | .recursive site b => .recursive site b.eraseInputs
  | .changeArgs site b => .changeArgs site b.eraseInputs
  | .container l _ use b => .container l [] use b.eraseInputs
  | .takeLast l s _ yes no => .takeLast l s .empty yes.eraseInputs no.eraseInputs
  -- 拒发、取消会改变指令，保留协议动作供实例化检查。
  | .channel site b => .channel site b.eraseInputs
  | .parReturn site b => .parReturn site.spec.serial b.eraseInputs
  | .parallel site b => .parallel site.arms.serial b.eraseInputs
  | .view site b => .view site b.eraseInputs
  | .lexical stmt b => .lexical stmt b.eraseInputs
  | .branch x l r => .branch x l.eraseInputs r.eraseInputs
  | .scope b k => .scope b.eraseInputs k.eraseInputs
  | .loop x b k => .loop x b.eraseInputs k.eraseInputs
  | .call sig b yes no => .call sig b.eraseInputs yes.eraseInputs no.eraseInputs

def acceptsStatic (host : List Key) (hs : Cases Handler) (body : Body) :=
  (lower host hs body.eraseInputs).isSome

variable {α β : Type}

-- 两种动态块都先执行不含 free 的事件，再清理局部名字。
def ElementBlock (xs : List Instr) : Prop :=
  ∃ (events : List Event) (locals : List Name),
    xs = events.map Event.instr ++ locals.map Instr.free

theorem session_block (l : RecGrow.Layout) (vs : List Nat) (b : RecUse.Body) :
    ElementBlock (RecUse.code l vs b) := ⟨_,_,rfl⟩

theorem take_block (u : TakeLast.Program) (i : TakeLast.Input) :
    ElementBlock (TakeLast.code u i) := by
  cases i <;> exact ⟨_,_,rfl⟩

-- 保留分支、循环和动态块的来源。并行交错只替换读写段。
inductive Corresponds : Piece → Piece → Prop where
  | identical (p) : Corresponds p p
  | seq : Corresponds a b → Corresponds c d → Corresponds (a.seq c) (b.seq d)
  | branch : Corresponds a b → Corresponds c d → Corresponds (a.branch c) (b.branch d)
  | loop : Corresponds a b → Corresponds a.repeatBody b.repeatBody
  | elements (l) {xs ys} : ElementBlock xs → ElementBlock ys →
      Corresponds (Unified.elements l xs) (Unified.elements l ys)
  | schedule (front back a b) : Corresponds
      (.block (front ++ (UnifiedParallel.ops a ++ back)))
      (.block (front ++ (UnifiedParallel.ops b ++ back)))

private def Same (a b : EdgesAt α) := ∀ i, Option.Rel Corresponds (a i) (b i)

private inductive Match : Option (EdgesAt α) → Option (EdgesAt α) → Prop where
  | fail : Match none none
  | ok : Same a b → Match (some a) (some b)

private theorem Match.identical (r : Option (EdgesAt α)) : Match r r := by
  cases r
  · exact .fail
  · apply Match.ok
    intro i
    cases ‹EdgesAt α› i
    · exact .none
    · exact .some (.identical _)

private theorem fixed {o : Option β} {l r : β → Option (EdgesAt α)}
    (h : ∀ v, Match (l v) (r v)) : Match (o >>= l) (o >>= r) := by
  cases o with
  | none => exact .fail
  | some v => exact h v

private theorem Match.chain {x y : Option (EdgesAt α)}
    {l r : EdgesAt α → Option (EdgesAt β)} (m : Match x y)
    (h : ∀ a b, Same a b → Match (l a) (r b)) : Match (x >>= l) (y >>= r) := by
  cases m with
  | fail => exact .fail
  | ok s => exact h _ _ s

private theorem same_before {a b : EdgesAt α} (h : Same a b) {p q : Piece}
    (pair : Corresponds p q) : Same (before p a) (before q b) := by
  intro i
  unfold before
  have rel := h i
  generalize a i = x, b i = y at *
  cases rel with
  | none => exact .none
  | some ok => exact .some (pair.seq ok)

private theorem same_pre {a b : EdgesAt α} (h : Same a b) (xs : List Instr) :
    Same (Loop.prepend xs a) (Loop.prepend xs b) :=
  same_before h (.identical _)

private theorem same_choice {a b c d : EdgesAt α} (l : Same a b) (r : Same c d) :
    Same (fun i => Loop.choose (a i) (c i)) (fun i => Loop.choose (b i) (d i)) := by
  intro i
  have lhs := l i
  have rhs := r i
  dsimp only
  generalize a i = x, b i = y, c i = z, d i = w at *
  cases lhs <;> cases rhs
  · exact .some (Corresponds.branch (by assumption) (by assumption))
  · exact .some (by assumption)
  · exact .some (by assumption)
  · exact .none

private theorem same_cycle {x : Name} {a b : Option Piece} (h : Option.Rel Corresponds a b) :
    Corresponds (Loop.cycle x a) (Loop.cycle x b) := by
  cases h with
  | none => exact .identical _
  | some ok => exact .loop (ok.seq (.identical _))

private def Related (k q : KontAt α) := ∀ d st ns, Match (k d st ns) (q d st ns)

private theorem onLeave {k q : KontAt α} {x y : Option (EdgesAt α)}
    (h : Related k q) (tail : Match x y) (st : State) (ns : List Name) :
    Related (Loop.onLeave st ns k x) (Loop.onLeave st ns q y) := by
  intro d mid names
  cases d with
  | ret => exact h _ _ _
  | jump flow =>
    cases flow with
    | continueLoop | breakLoop => exact h _ _ _
    | fallthrough =>
      apply fixed
      intro ops
      apply tail.chain
      exact fun _ _ same => .ok (same_pre same ops)

private theorem onLoop {k q : KontAt α} {x y : EdgesAt α}
    (h : Related k q) (tail : Same x y) (st : State) (ns : List Name) :
    Related (Loop.onLoop st ns k x) (Loop.onLoop st ns q y) := by
  intro d mid names
  cases d with
  | ret =>
    apply (h _ _ _).chain
    intro a b same
    exact .ok (by intro i; cases i with
      | none => exact .none
      | some i => exact same i)
  | jump flow =>
    apply fixed
    intro ops
    cases flow with
    | continueLoop | fallthrough => exact .identical _
    | breakLoop =>
      apply Match.ok
      intro i
      cases i with
      | none => exact .none
      | some i => exact same_pre tail ops i

private theorem whenReady {p : Prop} [Decidable p] {x y : Option (EdgesAt α)}
    (ok : Match x y) : Match (if p then x else none) (if p then y else none) := by
  split
  · exact ok
  · exact .fail

private theorem erased (host : List Key) (a : Access) (st : State) (ns : List Name)
    (body : Body) {k q : KontAt α} (h : Related k q) :
    Match (emit host a st ns k body) (emit host a st ns q body.eraseInputs) := by
  induction body generalizing α a st ns with
  | leave => exact h _ _ _
  | step es rest ih =>
    rw [Body.eraseInputs,emit,emit]
    apply fixed
    intro _
    apply fixed
    intro mid
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_pre same _)
  | direct site rest ih =>
    rw [Body.eraseInputs,emit,emit]
    apply fixed
    intro _
    apply fixed
    rintro ⟨mid,ops⟩
    apply fixed
    intro _
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_pre same _)
  | changeArgs site rest ih =>
    rw [Body.eraseInputs,emit,emit]
    apply fixed
    rintro ⟨mid,piece⟩
    apply fixed
    intro _
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_before same (.identical _))
  | channel _ _ ih =>
    rw [Body.eraseInputs,emit,emit]
    apply fixed
    rintro ⟨start,out⟩
    apply fixed
    intro code
    apply fixed
    intro _
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_pre same _)
  | parReturn site _ ih =>
    rw [Body.eraseInputs,emit,emit]
    dsimp only [UnifiedJoin.Spec.serial]
    apply fixed
    intro _
    apply fixed
    rintro ⟨out,handoff⟩
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_before same (.schedule _ handoff _ _))
  | parallel site _ ih =>
    rw [Body.eraseInputs,emit,emit]
    dsimp only [UnifiedParallel.Arms.serial]
    apply whenReady
    apply (ih _ _ _ h).chain
    intro _ _ same
    have pair := Corresponds.schedule [] [] site.trace site.arms.serial.trace
    simp only [List.nil_append,List.append_nil] at pair
    exact .ok (same_before same pair)
  | view _ _ ih =>
    rw [Body.eraseInputs,emit,emit]
    apply fixed
    intro q
    apply (ih _ _ _ h).chain
    exact fun _ _ same => .ok (same_before same (.identical _))
  | recursive _ _ ih | lexical _ _ ih | container _ _ _ _ ih =>
    rw [Body.eraseInputs,emit,emit]
    split
    case isFalse => exact .fail
    apply (ih _ _ _ h).chain
    intro _ _ same
    first
    | exact .ok (same_before same (.identical _))
    | exact .ok (same_before same (.elements _ (session_block ..) (session_block ..)))
  | takeLast l s input yes no ih jh =>
    rw [Body.eraseInputs,emit,emit]
    split
    case isFalse => exact .fail
    apply fixed
    intro p
    apply (ih _ _ _ h).chain
    intro _ _ left
    apply (jh _ _ _ h).chain
    intro _ _ right
    exact .ok (same_choice (same_before left (.elements _ (take_block ..) (take_block ..)))
      (same_before right (.elements _ (take_block ..) (take_block ..))))
  | branch x l r ih jh =>
    rw [Body.eraseInputs,emit,emit]
    split
    case isFalse => exact .fail
    apply (ih _ _ _ h).chain
    intro _ _ left
    apply (jh _ _ _ h).chain
    exact fun _ _ right => .ok (same_pre (same_choice left right) _)
  | scope inner next ih jh =>
    rw [Body.eraseInputs,emit,emit]
    exact ih _ _ _ (onLeave h (jh _ _ _ h) st ns)
  | loop x inner next ih jh =>
    rw [Body.eraseInputs,emit,emit]
    split
    case isFalse => exact .fail
    apply (jh _ _ _ h).chain
    intro l r tail
    apply (ih _ _ _ (onLoop h tail st ns)).chain
    intro left right back
    apply Match.ok
    intro i
    have eq := same_choice tail (c := fun i => left (some i)) (d := fun i => right (some i))
      (fun i => back (some i)) i
    dsimp only at eq
    unfold Loop.nested
    generalize Loop.choose (l i) (left (some i)) = u,
      Loop.choose (r i) (right (some i)) = v at eq ⊢
    cases eq with
    | none => exact .none
    | some ok => exact .some (.seq (.identical _) (.seq (same_cycle (back none)) ok))
  | call sig callee yes no ih left right =>
    rw [Body.eraseInputs,emit,emit]
    dsimp only
    apply whenReady
    apply ih
    intro d mid names
    cases d with
    | jump => exact .fail
    | ret t v =>
      cases t
      all_goals
        apply fixed
        rintro ⟨out,ops⟩
        first | apply (left _ _ _ h).chain | apply (right _ _ _ h).chain
        exact fun _ _ same => .ok (same_pre same _)

-- 分支也可能没有到达当前出口。任意入口处擦除输入都保留该出口是否存在。
theorem input_shape_at (host : List Key) (hs : Cases Handler) (st : State)
    (ns : List Name) (body : Body) :
    Option.Rel Corresponds
      ((emit host unrestricted st ns (Control.finish host hs) body).bind fun edges => edges ())
      ((emit host unrestricted st ns (Control.finish host hs) body.eraseInputs).bind fun edges => edges ()) := by
  have rel := erased host unrestricted st ns body
    (k := Control.finish host hs) (q := Control.finish host hs) (fun _ _ _ => .identical _)
  generalize emit host unrestricted st ns (Control.finish host hs) body = x at *
  generalize emit host unrestricted st ns (Control.finish host hs) body.eraseInputs = y at *
  cases rel with
  | fail => exact .none
  | ok same => exact same ()

theorem input_shape (host : List Key) (hs : Cases Handler) (body : Body) :
    Option.Rel Corresponds (lower host hs body) (lower host hs body.eraseInputs) :=
  input_shape_at host hs {} [] body

theorem input_independent (host : List Key) (hs : Cases Handler) (body : Body) :
    (lower host hs body).isSome = acceptsStatic host hs body := by
  unfold acceptsStatic
  have eq := input_shape host hs body
  generalize lower host hs body = x, lower host hs body.eraseInputs = y at eq ⊢
  cases eq <;> rfl

theorem static_checked {host : List Key} {hs : Cases Handler} {body : Body}
    (pass : acceptsStatic host hs body = true) :
    ∃ piece, lower host hs body = some piece ∧ E.Capability.check host piece.code = some piece.plan := by
  rw [← input_independent] at pass
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp pass
  exact ⟨_,ok,checked ok⟩

end SHITalgebra.L1.Unified
