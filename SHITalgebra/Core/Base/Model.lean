/-! 直线程序。槽位名访问当前内容，别名指向绑定时的那个实例。
这里只检查存活性，操作是否拥有相应权限留给独立的检查。 -/
namespace SHITalgebra

abbrev Slot := Nat
abbrev Alias := Nat

inductive Place where
  | slot (s : Slot)
  | ref (a : Alias)
  deriving Repr

inductive Action where
  | bind (dst : Alias)
  | read
  | write (value : Nat)
  | free
  deriving Repr

inductive Op where
  | create (s : Slot) (initial : Nat)
  | use (src : Place) (action : Action)
  deriving Repr

def put {α : Type} (f : Nat → α) (key : Nat) (v : α) : Nat → α :=
  fun k => if k = key then v else f k

def execute {α : Type} (step : α → Op → Option α) (initial : α) : List Op → Option α
  | [] => some initial
  | op :: rest => (step initial op).bind fun next => execute step next rest

-- 参考语义。释放推进该槽位的世代，所有旧别名原样保留。
structure Heap where
  data : Slot → Option Nat := fun _ => none
  epoch : Slot → Nat := fun _ => 0
  refs : Alias → Option (Slot × Nat) := fun _ => none
  acc : Nat := 0

def Heap.lookup (h : Heap) : Place → Option Slot
  | .slot s => some s
  | .ref a => do
    let (s, g) ← h.refs a
    if g = h.epoch s then some s else none

def Heap.applyAt (h : Heap) (s : Slot) (value : Nat) : Action → Heap
  | .bind a => { h with refs := put h.refs a (some (s, h.epoch s)) }
  | .read => { h with acc := value }
  | .write n => { h with data := put h.data s (some n) }
  | .free => { h with data := put h.data s none, epoch := put h.epoch s (h.epoch s + 1) }

def Heap.step (h : Heap) : Op → Option Heap
  | .create s n =>
    if (h.data s).isSome then none else some { h with data := put h.data s (some n) }
  | .use p action => do
    let s ← h.lookup p
    let value ← h.data s
    return h.applyAt s value action

-- 检查器不读取载荷或世代。释放时从表中撤销指向同一槽位的所有实例别名。
structure Table where
  live : Slot → Bool := fun _ => false
  refs : Alias → Option Slot := fun _ => none

def Table.lookup (t : Table) : Place → Option Slot
  | .slot s => some s
  | .ref a => t.refs a

def Table.applyAt (t : Table) (s : Slot) : Action → Table
  | .bind a => { t with refs := put t.refs a (some s) }
  | .read | .write _ => t
  | .free => { live := put t.live s false
               refs := fun a => if t.refs a = some s then none else t.refs a }

def Table.step (t : Table) : Op → Option Table
  | .create s _ =>
    if t.live s then none else some { t with live := put t.live s true }
  | .use p action => do
    let s ← t.lookup p
    if t.live s then some (t.applyAt s action) else none

def run (program : List Op) := execute Heap.step {} program
def check (program : List Op) := (execute Table.step {} program).isSome

end SHITalgebra
