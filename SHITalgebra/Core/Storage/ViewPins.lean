import SHITalgebra.Core.Storage.LoanPins

/-! 具名共享切片。借用表给出根，范围表只记录当前名字能看到的区间。
父计划和整槽借用共用同一份保护，子视图的下标始终相对直接来源。 -/
namespace SHITalgebra.Storage.ViewPins

open Owner hiding check run
open Partition (Inside)

structure Frame (env : Env) where
  owner : LoanPins.Frame env
  ranges : Name → Option Block := fun _ => none

variable {env : Env} {f g : Frame env} {x y z : Name} {s lo hi i a : Nat}
  {st out : State} {b : Block} {c : Protection.Code}

-- 入口的已有借用均为整槽。后续切片只通过 slice 添加。
def start (owner : LoanPins.Frame env) : Frame env := { owner }

def OK (st : State) (f : Frame env) : Prop :=
  ∀ x b, f.ranges x = some b →
    let r := f.owner.loans.root x
    (f.owner.loans.gate r).openOwner = false ∧
    (f.owner.loans.gate r).allows r x .shared = true ∧
    ∃ s, env r = some s ∧ st.table.live s = true ∧ Inside b (st.block s)

theorem start_ok (o : LoanPins.Frame env) : OK st (start o) := by
  simp [OK,start]

def source (f : Frame env) (st : State) (x : Name) : Option Block := do
  let s ← env (f.owner.loans.root x)
  guard (st.table.live s)
  return (f.ranges x).getD (st.block s)

def slice (f : Frame env) (st : State) (x y : Name) (lo hi : Nat) : Option (Frame env) := do
  let parent ← source f st x
  let child ← LoanPins.enter f.owner .shared x y
  if lo ≤ hi ∧ hi ≤ parent.size then
    some ⟨child,put f.ranges y (some (SharedView.view parent lo hi))⟩
  else none

theorem slice_iff :
    slice f st x y lo hi = some g ↔
      ∃ p, source f st x = some p ∧ LoanPins.enter f.owner .shared x y = some g.owner ∧
        lo ≤ hi ∧ hi ≤ p.size ∧ g.ranges = put f.ranges y (some (SharedView.view p lo hi)) := by
  cases g
  cases h : source f st x <;> cases e : LoanPins.enter f.owner .shared x y <;>
    simp [slice,h,e,and_assoc,eq_comm]
  grind

theorem origin (pass : slice f st x y lo hi = some g) :
    g.owner.loans.root y = f.owner.loans.root x ∧
    ∃ s, env (f.owner.loans.root x) = some s ∧ g.owner.pins = s :: f.owner.pins := by
  obtain ⟨_,_,enter,_⟩ := slice_iff.mp pass
  obtain ⟨loan,pins⟩ := LoanPins.entered enter
  exact ⟨(Borrow.access_granted loan).1,pins⟩

-- 子区间按直接父区间计算，未读取过的空区间也有来源。
theorem subview (pass : slice f st x y lo hi = some g) (parent : f.ranges x = some b) :
    g.ranges y = some (SharedView.view b lo hi) ∧ Inside (SharedView.view b lo hi) b := by
  obtain ⟨p,src,_,le,fit,eq⟩ := slice_iff.mp pass
  obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
  change some ((f.ranges x).getD (st.block s)) = some p at same
  simp [parent] at same
  subst p
  exact ⟨by simp [eq,put],(SharedView.view_inside (a := 0) ⟨le,fit⟩).1⟩

private theorem inside_source (ok : OK st f) (src : source f st x = some b) :
    ∃ s, env (f.owner.loans.root x) = some s ∧ st.table.live s = true ∧ Inside b (st.block s) := by
  obtain ⟨s,bound,rest⟩ := Option.bind_eq_some_iff.mp src
  cases live : st.table.live s <;> simp [guard,live,failure] at rest
  subst b
  cases h : f.ranges x with
  | none => exact ⟨s,bound,live,by simp [Inside]⟩
  | some b => exact (ok x b h).2.2

theorem slice_ok (ok : OK st f) (pass : slice f st x y lo hi = some g) : OK st g := by
  obtain ⟨p,src,step,le,fit,ranges⟩ := slice_iff.mp pass
  have loan := (LoanPins.entered step).1
  obtain ⟨root,allow,closed,_⟩ := Borrow.access_granted loan
  intro z block seen
  rw [ranges,put] at seen
  dsimp only
  split at seen
  · subst z
    cases seen
    rw [root]
    obtain ⟨s,bound,live,inside⟩ := inside_source ok src
    refine ⟨closed,allow,s,bound,live,?_⟩
    simp only [Inside,SharedView.view] at inside ⊢
    exact ⟨inside.1,by omega,by omega⟩
  · rename_i ne
    have same : g.owner.loans.root z = f.owner.loans.root z := by
      rw [← (Borrow.enter_iff.mp loan).2.2.2.2]
      simp [Borrow.Loans.root,Borrow.Loans.extend,put,ne]
    rw [same]
    obtain ⟨off,reader,slot⟩ := ok z block seen
    refine ⟨(LoanPins.closed_iff loan).mpr (.inr off),?_,slot⟩
    by_cases eq : f.owner.loans.root z = f.owner.loans.root x
    · rw [eq] at reader ⊢
      exact (Borrow.shared_readers loan z).mpr (.inr reader)
    · rw [← (Borrow.enter_iff.mp loan).2.2.2.2]
      simpa [Borrow.Loans.extend,put,eq] using reader

-- 所有具名共享切片已进入词法借用表，无需再传视图槽列表。
def check (f : Frame env) (st : State) (c : Protection.Code) :=
  LoanPins.check f.owner [] st c

theorem pinned (ok : OK st f) (view : f.ranges x = some b) :
    ∃ s, env (f.owner.loans.root x) = some s ∧ s ∈ f.owner.pins ∧ Inside b (st.block s) := by
  obtain ⟨off,_,s,bind,_,inside⟩ := ok x b view
  exact ⟨s,bind,(f.owner.exactPins s).mpr ⟨_,off,bind⟩,inside⟩

-- 已有父切片时，进入子切片与退出后对存储计划的限制完全相同。
theorem same_protection (ok : OK st f) (view : f.ranges x = some b)
    (pass : slice f st x y lo hi = some g) :
    check g st c = some out ↔ check f st c = some out := by
  obtain ⟨_,bind,held,_⟩ := pinned ok view
  obtain ⟨_,_,entry,_⟩ := slice_iff.mp pass
  exact LoanPins.already_held entry bind (.inl held)

theorem every_prefix {part : List Proposal} (ok : OK st f) (cover : Covers st) (valid : Valid st)
    (pass : check f st c = some out) (pre : part <+: Protection.erase c) :
    ∃ mid, run st part = some mid ∧ Valid mid ∧ OK mid f ∧
      Impact.Held f.owner.pins st.block mid := by
  have plan : Protection.check f.owner.pins st c = some out := by
    simpa only [check,LoanPins.check,List.append_nil] using pass
  obtain ⟨mid,ran,safe,held⟩ := Protection.all_prefix cover valid plan pre
  refine ⟨mid,ran,safe,?_,held⟩
  intro z block seen
  obtain ⟨off,reader,s,bind,_,inside⟩ := ok z block seen
  obtain ⟨live,same,_⟩ := held s ((f.owner.exactPins s).mpr ⟨_,off,bind⟩)
  exact ⟨off,reader,s,bind,live,by rwa [same]⟩

-- 使用子块的实际存储出口与父帧继续。子名字在该帧不可见。
theorem resume (ok : OK st f) (cover : Covers st) (valid : Valid st)
    (entry : slice f st x y lo hi = some g) (pass : check g st c = some out) :
    OK out f ∧ f.ranges y = none ∧ f.owner.loans.alias y = none ∧ env y = none ∧
      Impact.Held f.owner.pins st.block out := by
  obtain ⟨_,_,step,_⟩ := slice_iff.mp entry
  obtain ⟨s,found,_⟩ := (origin entry).2
  obtain ⟨_,vacant,fresh,_⟩ := Borrow.enter_iff.mp (LoanPins.entered step).1
  have gone : f.ranges y = none := by
    cases seen : f.ranges y with
    | none => rfl
    | some b =>
      obtain ⟨_,bound,_⟩ := pinned ok seen
      simp [Borrow.Loans.root,fresh,vacant] at bound
  have outer : check f st (.scope s c) = some out := by
    unfold check at *
    rwa [← LoanPins.scope step found]
  obtain ⟨mid,ran,_,restored,held⟩ := every_prefix ok cover valid outer (List.prefix_refl _)
  rw [Protection.replay outer] at ran
  cases ran
  exact ⟨restored,gone,fresh,vacant,held⟩

-- 只能从当前帧的切片名读取，不能回退到根块的长度。
def read (f : Frame env) (x : Name) (i : Nat) : Option Nat := do
  let b ← f.ranges x
  if i < b.size then some (b.base + i) else none

theorem read_iff : read f x i = some a ↔
    ∃ b, f.ranges x = some b ∧ i < b.size ∧ b.base + i = a := by
  cases h : f.ranges x <;> simp [read,h]

-- 同根的任何名字都不能通过整槽写入绕过活动共享视图。
theorem frozen (pass : slice f st x y lo hi = some g)
    (same : g.owner.loans.root z = f.owner.loans.root x) (n : Nat) :
    Borrow.authorize g.owner.loans (.write z n) = none := by
  obtain ⟨_,_,entry,_⟩ := slice_iff.mp pass
  have lock := (Borrow.access_granted (LoanPins.entered entry).1).2.2.2
  cases h : g.owner.loans.gate (f.owner.loans.root x) <;>
    simp [h,Borrow.Gate.frozen,Borrow.authorize,same,Borrow.Gate.allows] at lock ⊢

theorem expired (ok : OK st f) (cover : Covers st) (valid : Valid st)
    (entry : slice f st x y lo hi = some g) (pass : check g st c = some out)
    (z : Name) (i j : Nat) :
    read f y i = none ∧ slice f out y z i j = none := by
  obtain ⟨_,gone,fresh,vacant,_⟩ := resume ok cover valid entry pass
  simp [read,gone,slice,source,Borrow.Loans.root,fresh,vacant]

theorem backed {part : List Proposal} (ok : OK st f) (cover : Covers st) (valid : Valid st)
    (pass : check f st c = some out) (pre : part <+: Protection.erase c)
    (access : read f x i = some a) :
    ∃ mid s, run st part = some mid ∧ env (f.owner.loans.root x) = some s ∧
      mid.table.live s = true ∧ mid.block s = st.block s ∧
      Split.Contains (st.block s) a ∧ mid.memory a = some (st.block s).backing := by
  obtain ⟨b,view,lt,rfl⟩ := read_iff.mp access
  obtain ⟨s,bind,pin,inside⟩ := pinned ok view
  obtain ⟨mid,ran,_,_,kept⟩ := every_prefix ok cover valid pass pre
  obtain ⟨live,same,storage⟩ := kept s pin
  unfold Inside at inside
  refine ⟨mid,s,ran,bind,live,same,by unfold Split.Contains; omega,?_⟩
  have mem := storage (b.base + i - (st.block s).base) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at mem

end SHITalgebra.Storage.ViewPins
