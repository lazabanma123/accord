import SHITalgebra.Core.E.Program
import SHITalgebra.Core.Storage.Bundle

/-! 为顺序 E 计划检查固定的子槽 → 父槽依赖。一次检查使用所有可能来源的并集。
检查器只读取静态表，证明覆盖任意有限观察，包括生成的清理序列中途。 -/
namespace SHITalgebra.E.Dep
open Owner
open Bundle (Links Valid)
open Structured (Code)

variable {d : Links} {f m g : State} {xs ys : List Instr} {full : Bool}

def scan (d : Links) (f : State) : List Instr → Option State
  | [] => some f
  | i :: rest => do
    let u ← f.advance [i]
    if Bundle.valid d u.table then scan d u rest else none

theorem scan_append : scan d f (xs ++ ys) = (scan d f xs).bind (fun u => scan d u ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,scan,bind,Option.bind]
    cases f.advance [i] with
    | none => rfl
    | some u => by_cases h : Bundle.valid d u.table = true <;> simp [h,ih,Option.bind]

theorem scanned (ok : scan d f xs = some g) :
    f.advance xs = some g ∧ (Valid d f.table → Valid d g.table) := by
  induction xs generalizing f with
  | nil => cases ok; exact ⟨Frame.advance_iff.mpr rfl,id⟩
  | cons i xs ih =>
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · rename_i live
      obtain ⟨last,v⟩ := ih rest
      exact ⟨Target.cat first last,fun _ => v ((Bundle.valid_iff _ _).mp live)⟩
    · contradiction

section Dependencies

-- 固定依赖只限制每步之后的活槽集合。新增一条原本可达的边不增加限制。
variable {l r : Links}

theorem scan_weaken (sub : ∀ ⦃c p⦄, (c, p) ∈ l → Bundle.Needs d c p)
    (ok : scan d f xs = some g) : scan l f xs = some g := by
  induction xs generalizing f with
  | nil => exact ok
  | cons i xs ih =>
    obtain ⟨u, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    case isFalse => contradiction
    rename_i gate
    have valid : Valid l u.table := fun _ _ edge live =>
      ((Bundle.valid_iff _ _).mp gate).ancestors live (sub edge)
    simp [scan, first, (Bundle.valid_iff _ _).mpr valid, ih rest]

-- 相同程序按并集检查，恰好要求它在两组约束下分别通过且到达这个出口。
theorem scan_union :
    scan (l ++ r) f xs = some g ↔ scan l f xs = some g ∧ scan r f xs = some g := by
  induction xs generalizing f with
  | nil => simp [scan]
  | cons i xs ih =>
    cases first : f.advance [i] with
    | none => simp [scan, first]
    | some u =>
      have gate : Bundle.valid (l ++ r) u.table =
          (Bundle.valid l u.table && Bundle.valid r u.table) := List.all_append
      cases hl : Bundle.valid l u.table <;> cases hr : Bundle.valid r u.table <;>
        simp [scan, first, gate, hl, hr, ih]

-- 极小见证。只让 c 及其所有祖先存活，以槽号本身为所有者名。
private noncomputable def ancestorsOf (d : Links) (c : Slot) : State := by
  classical
  refine ⟨fun x => if Bundle.Needs d c x then some x else none,
    {live := fun p => decide (Bundle.Needs d c p)}, ?_, fun _ _ => rfl⟩
  constructor
  · intro s
    simp only [decide_eq_true_eq]
    constructor
    · exact fun h => ⟨s, ite_eq_left h⟩
    · rintro ⟨x, hx⟩
      split at hx <;> grind
  · intro x y s hx hy
    split at hx <;> split at hy <;> grind

private theorem read_probe (d l : Links) (c : Slot) :
    scan l (ancestorsOf d c) [.read c] = some (ancestorsOf d c) ↔
      Valid l (ancestorsOf d c).table := by
  let a := ancestorsOf d c
  have own : a.env c = some c := by simp [a, ancestorsOf, Bundle.Needs.self]
  have live := (a.owns.cover c).mpr ⟨c, own⟩
  have step : a.advance [.read c] = some a := by
    apply Frame.advance_iff.mpr
    simp [evalWith, lower, resolve, own, execute, Table.step, Table.lookup, live, Table.applyAt]
  change scan l a [.read c] = some a ↔ Valid l a.table
  simp [scan, step, Bundle.valid_iff]

theorem scan_refines_iff :
    (∀ (a b : State) (code : List Instr), scan d a code = some b → scan l a code = some b) ↔
      ∀ c p, Bundle.Needs l c p → Bundle.Needs d c p := by
  constructor
  · intro sub c p path
    have live (s : Slot) : (ancestorsOf d c).table.live s = true ↔ Bundle.Needs d c s := by
      simp [ancestorsOf]
    have base : Valid d (ancestorsOf d c).table :=
      fun _ _ edge h => (live _).mpr (.parent ((live _).mp h) edge)
    have valid := (read_probe d l c).mp (sub _ _ _ ((read_probe d d c).mpr base))
    exact (live p).mp (valid.ancestors ((live c).mpr .self) path)
  · exact fun sub _ _ _ => scan_weaken fun _ _ edge => sub _ _ (.parent .self edge)

theorem scan_eq_iff :
    scan l = scan r ↔ ∀ c p, Bundle.Needs l c p ↔ Bundle.Needs r c p := by
  constructor
  · intro eq c p
    exact ⟨(scan_refines_iff (d := r) (l := l)).mp (by rw [eq]; simp) c p,
      (scan_refines_iff (d := l) (l := r)).mp (by rw [eq]; simp) c p⟩
  · intro same
    funext a code
    exact Option.ext fun _ =>
      ⟨scan_refines_iff.mpr (fun c p => (same c p).mpr) _ _ _,
       scan_refines_iff.mpr (fun c p => (same c p).mp) _ _ _⟩

end Dependencies

-- 记录变化范围以便只比较有限个名字。证明字段不参与执行。
structure Result (f : State) where
  out : State
  keys : List Name
  stable : Outside f out keys

abbrev Walk := (f : State) → Option (Result f)

def block (d : Links) (xs : List Instr) : Walk := fun f =>
  match h : scan d f xs with
  | none => none
  | some g => some ⟨g,xs.flatMap touched,(frame_effect (Frame.advance_iff.mp (scanned h).1)).1⟩

def seq (a b : Walk) : Walk := fun f => do
  let x ← a f
  let y ← b x.out
  return ⟨y.out,x.keys ++ y.keys,by
    intro z away
    simp only [List.mem_append,not_or] at away
    exact (y.stable z away.2).trans (x.stable z away.1)⟩

def choice (a b : Walk) : Walk := fun f => do
  let x ← a f
  let y ← b f
  if same x.out y.out (x.keys ++ y.keys) then some x else none

def loop (a : Walk) : Walk := fun f => do
  let x ← a f
  if same f x.out x.keys then some ⟨f,[],fun _ _ => rfl⟩ else none

def Pass (w : Walk) (f g : State) : Prop := ∃ r, w f = some r ∧ r.out = g

variable {a b : Walk}

theorem pass_block (h : Pass (block d xs) f g) : scan d f xs = some g := by
  obtain ⟨r,ok,rfl⟩ := h
  unfold block at ok
  split at ok
  · contradiction
  · cases ok; assumption

theorem pass_seq (h : Pass (seq a b) f g) : ∃ u, Pass a f u ∧ Pass b u g := by
  obtain ⟨r,ok,rfl⟩ := h
  obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,last,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_,⟨x,first,rfl⟩,⟨y,last,rfl⟩⟩

theorem pass_choice (h : Pass (choice a b) f g) : Pass a f g ∧ Pass b f g := by
  obtain ⟨r,ok,rfl⟩ := h
  obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,last,eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq
  · rename_i agree
    cases eq
    exact ⟨⟨r,first,rfl⟩,⟨y,last,((same_iff r.stable y.stable).mp agree).symm⟩⟩
  · contradiction

theorem pass_loop (h : Pass (loop a) f g) : f = g ∧ Pass a f f := by
  obtain ⟨r,ok,rfl⟩ := h
  obtain ⟨x,first,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · rename_i agree
    cases eq
    exact ⟨rfl,x,first,((unchanged x.stable).mp agree).symm⟩
  · contradiction

def Reaches (d : Links) (f g : State) (xs : List Instr) (full : Bool) : Prop :=
  ∃ u, scan d f xs = some u ∧ (full = true → u = g)

theorem Reaches.next (first : Reaches d f m xs true) (last : Reaches d m g ys full) :
    Reaches d f g (xs ++ ys) full := by
  obtain ⟨u,step,endAt⟩ := first
  obtain ⟨v,rest,final⟩ := last
  exact ⟨v,by rw [scan_append,step,endAt rfl]; exact rest,final⟩

theorem Reaches.pause (pre : Reaches d f m xs false) : Reaches d f g xs false := by
  obtain ⟨u,step,_⟩ := pre
  exact ⟨u,step,by simp⟩

theorem cut (h : Pass (block d ys) f g) (pre : xs <+: ys) : Reaches d f g xs false := by
  obtain ⟨tail,rfl⟩ := pre
  have ok := pass_block h
  rw [scan_append] at ok
  obtain ⟨u,step,_⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨u,step,by simp⟩

-- ScopeStack 生成的调用只在 next 块后继续，caller 块直接返回。
def code (d : Links) : Code → Walk
  | .block ops _ => block d ops
  | .seq (.block ops .next) rest => seq (block d ops) (code d rest)
  | .branch l r => choice (code d l) (code d r)
  | _ => fun _ => none

theorem code_sound {c : Code} {port : Option Structured.Port}
    (ok : Pass (code d c) f g) (seen : Structured.Observe c xs port) :
    Reaches d f g xs port.isSome := by
  induction seen generalizing f g with
  | cut pre => exact cut (by simpa [code] using ok) pre
  | done => exact ⟨_,pass_block (by simpa [code] using ok),fun _ => rfl⟩
  | yes _ ih => exact ih (pass_choice (by rw [code] at ok; exact ok)).1
  | no _ ih => exact ih (pass_choice (by rw [code] at ok; exact ok)).2
  | @pause l r xs seen ih =>
    cases l <;> try simp [Pass,code] at ok
    rename_i ops port
    cases port <;> simp only [code] at ok
    · obtain ⟨_,first,_⟩ := pass_seq ok
      exact (ih first).pause
    · simp at ok
  | @leave l r xs seen ih =>
    cases l <;> try simp [Pass,code] at ok
    rename_i ops port
    cases port
    · cases seen
    · simp [code] at ok
  | @pass l r xs ys port first rest ih jh =>
    cases l <;> try simp [Pass,code] at ok
    rename_i ops dest
    cases dest
    · rw [code] at ok
      obtain ⟨_,left,right⟩ := pass_seq ok
      exact (ih left).next (jh right)
    · cases first
  | inside | returned => simp [Pass,code] at ok

def series (d : Links) : List Code → Walk
  | [] => block d []
  | c :: cs => seq (code d c) (series d cs)

def SeriesOK (d : Links) (f g : State) (cs : List Code) : Prop :=
  ∀ ⦃ops done⦄, StackSeries.Trace cs ops done → Reaches d f g ops done

theorem series_sound {cs : List Code} (ok : Pass (series d cs) f g) : SeriesOK d f g cs := by
  intro ops done seen
  induction seen generalizing f with
  | done => exact ⟨_,pass_block ok,fun _ => rfl⟩
  | pause pre =>
    obtain ⟨_,left,_⟩ := pass_seq ok
    exact (code_sound left pre).pause
  | next first _ ih =>
    obtain ⟨_,left,right⟩ := pass_seq ok
    exact (code_sound left first).next (ih right)

theorem SeriesOK.append {cs ds : List Code} (left : SeriesOK d f m cs)
    (right : SeriesOK d m g ds) : SeriesOK d f g (cs ++ ds) := by
  intro ops done seen
  rcases seen.split with ⟨pre,rfl⟩ | ⟨_,_,rfl,first,rest⟩
  · exact (left pre).pause
  · exact (left first).next (right rest)

-- 返回臂直接到出口。其余臂须回到判断点，包括跳往正常清理的 break。
-- 每臂只验一次，下面对任意选择序列归纳。
def edge (d : Links) (p : StackReturn.Program) (q : StackReturn.Plan) (i : Bool) : Walk :=
  match p.dest i with
  | .caller _ => series d (q.edges i)
  | .loop _ => seq (loop (series d (q.edges i))) (series d q.normal)

def mixed (d : Links) (p : StackReturn.Program) (q : StackReturn.Plan) : Walk :=
  seq (series d q.first) (choice (series d q.normal) (choice (edge d p q true) (edge d p q false)))

theorem mixed_sound {p : StackReturn.Program} {q : StackReturn.Plan}
    (ok : Pass (mixed d p q) f g) (bs : List Bool) : SeriesOK d f g (StackReturn.run p q bs) := by
  obtain ⟨head,start,rest⟩ := pass_seq ok
  obtain ⟨tail,arms⟩ := pass_choice rest
  have normal := series_sound tail
  apply (series_sound start).append
  induction bs with
  | nil => exact normal
  | cons i bs ih =>
    have path : Pass (edge d p q i) head g := by
      cases i
      · exact (pass_choice arms).2
      · exact (pass_choice arms).1
    unfold edge at path
    cases dest : p.dest i with
    | caller r =>
      rw [dest] at path
      simpa only [StackReturn.follow,dest] using series_sound path
    | loop flow =>
      rw [dest] at path
      obtain ⟨_,back,_⟩ := pass_seq path
      have part := series_sound (pass_loop back).2
      cases flow <;> simp only [StackReturn.follow,dest]
      · exact part.append ih
      · exact part.append ih
      · exact part.append normal

def walk (d : Links) : Plan → Walk
  | .block ops => block d ops
  | .call c => code d c
  | .mixed p q => mixed d p q
  | .seq l r => seq (walk d l) (walk d r)
  | .branch l r => choice (walk d l) (walk d r)
  | .loop body => loop (walk d body)

variable {q : Plan} {p : Program}

theorem walk_sound (ok : Pass (walk d q) f g) (seen : Observe q xs full) :
    Reaches d f g xs full := by
  induction seen generalizing f g with
  | cut pre => exact cut ok pre
  | done => exact ⟨_,pass_block ok,fun _ => rfl⟩
  | pause pre => exact code_sound ok pre
  | returned last => exact code_sound ok last
  | mixed bs trace => exact mixed_sound ok bs trace
  | left _ ih => exact ih (pass_choice ok).1
  | right _ ih => exact ih (pass_choice ok).2
  | first _ ih =>
    obtain ⟨_,left,_⟩ := pass_seq ok
    exact (ih left).pause
  | next _ _ ih jh =>
    obtain ⟨_,left,right⟩ := pass_seq ok
    exact (ih left).next (jh right)
  | stop => exact ⟨f,rfl,fun _ => (pass_loop ok).1⟩
  | inside _ ih => exact (ih (pass_loop ok).2).pause
  | again _ _ ih jh => exact (ih (pass_loop ok).2).next (jh ok)

-- 依赖表是片段契约的一部分。没有依赖时直接使用原检查器。
def accepts (d : Links) (f : State) (q : Plan) : Bool :=
  d.isEmpty || (d.all (fun e => e.1 != e.2) && Bundle.valid d f.table && (walk d q f).isSome)

def build (d : Links) (f : State) (p : Program) : Option (State × Plan) :=
  (E.build f p).filter fun pair => accepts d f pair.2

def check (d : Links) (p : Program) : Option Plan :=
  (E.Program.check p).filter (accepts d Frame.start)

theorem no_links : check [] p = E.Program.check p := by
  unfold check
  cases E.Program.check p <;> rfl

theorem build_iff : build d f p = some (g,q) ↔
    E.build f p = some (g,q) ∧ accepts d f q = true := by
  simp [build,Option.filter_eq_some_iff]

theorem check_iff : check d p = some q ↔ build d Frame.start p = some (Frame.start,q) := by
  simp [check,Option.filter_eq_some_iff,build_iff,E.Program.check_iff]

theorem sound (ok : build d f p = some (g,q)) : E.Safe f q g :=
  E.sound (build_iff.mp ok).1

theorem prefix_sound {h : Heap} (ok : build d f p = some (g,q)) (wf : NoFuture h)
    (entry : project h = f.table) (seen : Observe q xs full) (pre : ys <+: xs) :
    ∃ e k, evalWith Heap.step f.env h ys = some (e,k) ∧ OwnOK e (project k) ∧
      NoFuture k ∧ Valid d (project k) := by
  obtain ⟨base,pass⟩ := build_iff.mp ok
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at pass
  rcases pass with nil | ⟨⟨_,init⟩,r,run⟩
  · obtain ⟨e,k,ran,owns,safe⟩ := E.prefix_sound base wf entry seen pre
    cases d
    · exact ⟨e,k,ran,owns,safe,by simp [Bundle.Valid]⟩
    · contradiction
  obtain ⟨_,steps,_⟩ := walk_sound (g := r.out) ⟨r,run,rfl⟩ seen
  obtain ⟨tail,rfl⟩ := pre
  rw [scan_append] at steps
  obtain ⟨u,first,_⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨advance,live⟩ := scanned first
  have typed := Frame.advance_iff.mp advance
  rw [← entry] at typed
  obtain ⟨owns,k,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ f.owns) typed
  exact ⟨_,k,ran,proj.symm ▸ owns,safe,proj.symm ▸ live ((Bundle.valid_iff _ _).mp init)⟩

-- 同一条后续清理路径须同时尊重两臂的所有候选父槽。
theorem merged {l r : Links} {h : Heap} (ok : build (l ++ r) f p = some (g,q))
    (wf : NoFuture h) (entry : project h = f.table) (seen : Observe q xs full) (pre : ys <+: xs) :
    ∃ e k, evalWith Heap.step f.env h ys = some (e,k) ∧ Valid l (project k) ∧ Valid r (project k) := by
  obtain ⟨e,k,ran,_,_,both⟩ := prefix_sound ok wf entry seen pre
  exact ⟨e,k,ran,fun _ _ edge => both (List.mem_append_left _ edge),
    fun _ _ edge => both (List.mem_append_right _ edge)⟩

theorem ancestors {h : Heap} (ok : build d f p = some (g,q)) (wf : NoFuture h)
    (entry : project h = f.table) (seen : Observe q xs full) (pre : ys <+: xs) :
    ∃ e k, evalWith Heap.step f.env h ys = some (e,k) ∧
      ∀ ⦃s a⦄, Bundle.Needs d s a → (project k).live s = true → (project k).live a = true := by
  obtain ⟨e,k,ran,_,_,live⟩ := prefix_sound ok wf entry seen pre
  exact ⟨e,k,ran,fun _ _ path child => live.ancestors child path⟩

theorem closed (ok : check d p = some q) (seen : Observe q xs true) :
    Owner.ClosedRun xs :=
  E.Program.closed (E.Program.check_iff.mpr (build_iff.mp (check_iff.mp ok)).1) seen

end SHITalgebra.E.Dep
