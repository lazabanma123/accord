/-! C11 ac_dense_at 的布局与下标判定。Option Header 只表示指针是否为空以及
参与判定的头字段。成功值是相对元素区起点的字节偏移，不缓存指针或元素。 -/
namespace Accord.C11.DenseLayout

structure Header where
  cursor : Nat
  alignment : Nat
  bytes : Nat
  length : Nat
  denseStride : Nat

structure Index where
  bits : Nat
  neg : Bool

-- ac_check_buffer 先于下标检查，dense_stride 最后检查。
def original (p : Option Header) (stride alignment : Nat) (i : Index) : Except String Nat :=
  match p with
  | none => .error "BUFFER"
  | some h =>
    if h.cursor ≠ 0 ∨ h.alignment < alignment ∨ stride = 0 ∨ h.length > h.bytes / stride then
      .error "BUFFER"
    else if i.neg || i.bits ≥ h.length then .error "BOUNDS"
    else if h.denseStride ≠ stride then .error "BUFFER"
    else .ok (i.bits * h.denseStride)

-- 判定本身不抛错，零次访问时无须报告无效布局。
inductive Decision where
  | invalid
  | mismatch (length : Nat)
  | ready (length stride : Nat)

def prepare (p : Option Header) (stride alignment : Nat) : Decision :=
  match p with
  | none => .invalid
  | some h =>
    if stride = 0 then .invalid
    else
      let valid := h.cursor == 0 && h.alignment ≥ alignment && h.length ≤ h.bytes / stride
      if valid && h.denseStride == stride then .ready h.length stride
      else if !valid then .invalid
      else .mismatch h.length

def Decision.lookup : Decision → Index → Except String Nat
  | .invalid, _ => .error "BUFFER"
  | .mismatch n, i => if i.neg || i.bits ≥ n then .error "BOUNDS" else .error "BUFFER"
  | .ready n stride, i => if i.neg || i.bits ≥ n then .error "BOUNDS" else .ok (i.bits * stride)

theorem lookup_eq (p : Option Header) (stride alignment : Nat) (i : Index) :
    (prepare p stride alignment).lookup i = original p stride alignment i := by
  cases p with
  | none => rfl
  | some h =>
    by_cases zero : stride = 0
    · simp [prepare, original, Decision.lookup, zero]
    · simp [prepare, original, zero]
      split <;> simp only [Decision.lookup] <;> grind

-- 状态可含当前循环变量及整个元素区。失败时保留已完成访问的状态和首个错误。
def run {α : Type} (check : α → Index → Except String Nat) (index : α → Index)
    (step : α → Nat → Except String α) : Nat → α → α × Option String
  | 0, s => (s, none)
  | n+1, s =>
    match check s (index s) with
    | .error e => (s, some e)
    | .ok offset =>
      match step s offset with
      | .error e => (s, some e)
      | .ok t => run check index step n t

theorem reuse_eq {α : Type} (header : α → Option Header) (stride alignment : Nat)
    (index : α → Index) (step : α → Nat → Except String α)
    (stable : ∀ s offset t, step s offset = .ok t → header t = header s)
    (n : Nat) (s : α) :
    run (fun _ => (prepare (header s) stride alignment).lookup) index step n s =
      run (fun t => original (header t) stride alignment) index step n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run, run, lookup_eq]
    cases original (header s) stride alignment (index s) with
    | error => rfl
    | ok offset =>
      simp only
      cases h : step s offset with
      | error => rfl
      | ok t => simpa only [stable s offset t h] using ih t

end Accord.C11.DenseLayout
