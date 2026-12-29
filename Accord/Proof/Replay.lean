import Accord.Proof.LoopPath

/-! 按完整路径重选创建槽号的证明见证。只涉及无别名整槽投影。
    保留所有名字、载荷和操作次序。这里不改动执行器，也不重写固定地址。 -/
namespace Accord.Projection.Replay
open SHITalgebra

structure Cursor where
  frame : E.State := Owner.Frame.start
  limit : Nat := 1

def Bounded (c : Cursor) := ∀ s, c.limit ≤ s → c.frame.table.live s = false

-- 只有创建时指定的槽已占用才另选空槽。limit 始终在本路径已选槽的上方。
def select (c : Cursor) : Owner.Instr → Owner.Instr
  | .create x s n => .create x (if c.frame.table.live s then c.limit else s) n
  | i => i

def nextLimit (c : Cursor) : Owner.Instr → Nat
  | .create _ s _ => max c.limit (s + 1)
  | _ => c.limit

def run (c : Cursor) : List Owner.Instr → Option (Cursor × List Owner.Instr)
  | [] => some (c,[])
  | i :: rest => do
    let j := select c i
    let out ← c.frame.advance [j]
    let (last,ys) ← run ⟨out,nextLimit c j⟩ rest
    return (last,j :: ys)

private theorem bound_step {c : Cursor} {i : Owner.Instr} {g : E.State} (bd : Bounded c)
    (ok : c.frame.advance [i] = some g) : Bounded ⟨g,nextLimit c i⟩ := by
  have ev := Owner.Frame.advance_iff.mp ok
  unfold Owner.evalWith at ev
  obtain ⟨⟨_,_⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,ran,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  intro s large
  cases i with
  | create x slot n =>
    cases hx : c.frame.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    obtain ⟨_,rfl⟩ := lo
    cases live : c.frame.table.live slot <;> simp [execute,Table.step,live] at ran
    simp [nextLimit] at large
    have ne : s ≠ slot := by omega
    change g.table.live s = false
    rw [← ran]
    simp [put,ne,bd s (by omega)]
  | move x y =>
    cases hx : c.frame.env x <;> cases hy : c.frame.env y <;>
      simp [Owner.lower,Owner.resolve,hx,hy] at lo
    obtain ⟨_,rfl⟩ := lo
    simp [execute] at ran
    exact (congrArg (fun t => t.live s) ran).symm.trans (bd s large)
  | free x | read x | write x _ =>
    cases hx : c.frame.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    rename_i slot
    obtain ⟨_,rfl⟩ := lo
    cases live : c.frame.table.live slot <;>
      simp [execute,Table.step,Table.lookup,live] at ran
    have absent := bd s large
    have ne : s ≠ slot := by intro eq; rw [eq,live] at absent; contradiction
    change g.table.live s = false
    rw [← ran]
    simp [Table.applyAt,put,ne,absent]

private theorem realizable {f : E.State} {i : Owner.Instr} {e : Owner.Env} {ops : List Op}
    (hit : Owner.resolve f.env i = some (e,ops)) (ok : (execute Table.step f.table ops).isSome) :
    ∃ g, f.advance [i] = some g ∧ g.env = e := by
  obtain ⟨t,ran⟩ := Option.isSome_iff_exists.mp ok
  have accepted : Owner.evalWith Table.step f.env f.table [i] = some (e,t) := by
    simp [Owner.evalWith,Owner.lower,hit,ran]
  unfold Owner.Frame.advance
  split <;> rename_i h <;> rw [accepted] at h
  · contradiction
  · cases h; exact ⟨_,rfl,rfl⟩

private theorem transport {c : Cursor} {f g : E.State} {i : Owner.Instr}
    (ok : f.advance [i] = some g) (same : domain c.frame = domain f) (bd : Bounded c) :
    ∃ out, c.frame.advance [select c i] = some out ∧ domain out = domain g := by
  have ev := Owner.Frame.advance_iff.mp ok
  unfold Owner.evalWith at ev
  obtain ⟨⟨_,_⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have dom (x) : (c.frame.env x).isSome = (f.env x).isSome := congrFun same x
  cases i with
  | create x s n =>
    cases hx : f.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    have vacant : c.frame.env x = none := by simpa [hx] using dom x
    let t := if c.frame.table.live s then c.limit else s
    have fresh : c.frame.table.live t = false := by
      unfold t
      split
      · exact bd c.limit (by omega)
      · rename_i h; simpa using h
    obtain ⟨out,hit,names⟩ := realizable (f := c.frame) (i := .create x t n)
      (e := put c.frame.env x (some t)) (ops := [.create t n])
      (by simp [Owner.resolve,vacant]) (by simp [execute,Table.step,fresh])
    refine ⟨out,hit,funext fun z => ?_⟩
    by_cases eq : z = x <;> simp [domain,names,← lo.1,put,eq,dom]
  | move x y =>
    cases hx : f.env x <;> cases hy : f.env y <;> simp [Owner.lower,Owner.resolve,hx,hy] at lo
    have vacant : c.frame.env y = none := by simpa [hy] using dom y
    obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp (show (c.frame.env x).isSome = true by rw [dom,hx];rfl)
    obtain ⟨out,hit,names⟩ := realizable (f := c.frame) (i := .move x y)
      (e := Owner.transfer c.frame.env x y) (ops := [])
      (by simp [Owner.resolve,src,vacant]) (by rfl)
    exact ⟨out,hit,funext fun z => by simp [domain,names,← lo.1,Owner.transfer,dom]⟩
  | free x =>
    cases hx : f.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp (show (c.frame.env x).isSome = true by rw [dom,hx];rfl)
    have live := (c.frame.owns.cover s).mpr ⟨x,src⟩
    obtain ⟨out,hit,names⟩ := realizable (f := c.frame) (i := .free x)
      (e := put c.frame.env x none) (ops := [.use (.slot s) .free])
      (by simp [Owner.resolve,src]) (by simp [execute,Table.step,Table.lookup,live])
    refine ⟨out,hit,funext fun z => ?_⟩
    by_cases eq : z = x <;> simp [domain,names,← lo.1,put,eq,dom]
  | read x =>
    cases hx : f.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp (show (c.frame.env x).isSome = true by rw [dom,hx];rfl)
    have live := (c.frame.owns.cover s).mpr ⟨x,src⟩
    obtain ⟨out,hit,names⟩ := realizable (f := c.frame) (i := .read x)
      (e := c.frame.env) (ops := [.use (.slot s) .read])
      (by simp [Owner.resolve,src]) (by simp [execute,Table.step,Table.lookup,live])
    refine ⟨out,hit,funext fun z => ?_⟩
    simp [domain,names,← lo.1,dom]
  | write x n =>
    cases hx : f.env x <;> simp [Owner.lower,Owner.resolve,hx] at lo
    obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp (show (c.frame.env x).isSome = true by rw [dom,hx];rfl)
    have live := (c.frame.owns.cover s).mpr ⟨x,src⟩
    obtain ⟨out,hit,names⟩ := realizable (f := c.frame) (i := .write x n)
      (e := c.frame.env) (ops := [.use (.slot s) (.write n)])
      (by simp [Owner.resolve,src]) (by simp [execute,Table.step,Table.lookup,live])
    refine ⟨out,hit,funext fun z => ?_⟩
    simp [domain,names,← lo.1,dom]

private theorem takeStep {f g : E.State} {i : Owner.Instr} {xs}
    (ok : f.advance (i :: xs) = some g) :
    ∃ m, f.advance [i] = some m ∧ m.advance xs = some g := by
  rw [show i :: xs = [i] ++ xs from rfl, Owner.Frame.advance_iff,Owner.eval_append] at ok
  obtain ⟨⟨_,_⟩,a,b⟩ := Option.bind_eq_some_iff.mp ok
  unfold Owner.Frame.advance
  split
  · rename_i bad; simp [a] at bad
  · rename_i hit; rw [a] at hit; cases hit
    exact ⟨_,rfl,Owner.Frame.advance_iff.mpr b⟩

private theorem run_append {a b xs ys} {c m d : Cursor}
    (first : run c a = some (m,xs)) (last : run m b = some (d,ys)) :
    run c (a ++ b) = some (d,xs ++ ys) := by
  induction a generalizing c xs with
  | nil => rw [run] at first; cases first; exact last
  | cons i a ih =>
    rw [run] at first
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp [run,step,ih tail]

private abbrev Names := Owner.Name → Bool

private def Follows (xs : List Owner.Instr) (a b : Names) : Prop :=
  ∀ c, Bounded c → domain c.frame = a →
    ∃ d ys, run c xs = some (d,ys) ∧ Bounded d ∧ domain d.frame = b

private theorem Follows.nil {a} : Follows [] a a :=
  fun c bd same => ⟨c,[],rfl,bd,same⟩

private theorem Follows.append {xs ys a b d} (one : Follows xs a b) (two : Follows ys b d) :
    Follows (xs ++ ys) a d := by
  intro c bd same
  obtain ⟨m,_,first,lim,names⟩ := one c bd same
  obtain ⟨out,_,last,good,final⟩ := two m lim names
  exact ⟨out,_,run_append first last,good,final⟩

private theorem fromAdvance {f g : E.State} {xs} (ok : f.advance xs = some g) :
    Follows xs (domain f) (domain g) := by
  induction xs generalizing f with
  | nil => rw [show f.advance [] = some f from rfl] at ok; cases ok; exact .nil
  | cons i xs ih =>
    obtain ⟨_,step,tail⟩ := takeStep ok
    intro c bd same
    obtain ⟨out,hit,names⟩ := transport step same bd
    obtain ⟨d,ys,more,lim,done⟩ :=
      ih tail ⟨out,nextLimit c (select c i)⟩ (bound_step bd hit) names
    exact ⟨d,select c i :: ys,by simp [run,hit,more],lim,done⟩

private theorem fromBlock {f g xs} (ok : E.Member f (.block xs) g) :
    Follows xs (domain f) (domain g) := by
  obtain ⟨_,pass⟩ := ok
  rw [E.build] at pass
  obtain ⟨_,adv,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  exact fromAdvance adv

private def dest (head : Option Names) (fall : Names) : Option Exit → Names
  | none => fall
  | some .returned => domain Owner.Frame.start
  | _ => head.getD (domain Owner.Frame.start)

private theorem follows {p xs d f h g} (path : Path p xs d) (fit : FitsBy domain p f h g) :
    Follows xs f (dest h g d) := by
  induction path generalizing f h g with
  | block => cases fit with | block ok => exact fromBlock ok
  | @exit e =>
    cases fit with
    | ret => exact .nil
    | jump ne => cases e <;> first | contradiction | exact Follows.nil
  | next _ _ first second => cases fit with | seq a b => exact (first a).append (second b)
  | @skip _ _ e _ _ ih => cases fit with | seq a _ =>
      have early := ih a
      cases e <;> exact early
  | left _ ih => cases fit with | branch a _ => exact ih a
  | right _ ih => cases fit with | branch _ b => exact ih b
  | done => cases fit with | loop t _ => exact fromBlock t
  | stop _ ih | ret _ ih =>
    cases fit with | loop t b =>
      have inner := ih b
      exact (fromBlock t).append inner
  | again choice _ _ first more =>
    have later := more fit
    cases fit with
    | loop t b =>
      rcases choice with rfl | rfl <;> exact ((fromBlock t).append (first b)).append later

-- 只擦除创建时的槽提示，保留创建的名字和初值。
def eraseHint : Owner.Instr → Owner.Instr
  | .create x _ n => .create x 0 n
  | i => i

theorem same_ops {c d xs ys} (hit : run c xs = some (d,ys)) :
    ys.map eraseHint = xs.map eraseHint := by
  induction xs generalizing c ys with
  | nil => rw [run] at hit; cases hit; rfl
  | cons i xs ih =>
    rw [run] at hit
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    rw [List.map_cons,List.map_cons,ih tail]
    cases i <;> rfl

theorem advance {c d xs ys} (hit : run c xs = some (d,ys)) :
    c.frame.advance ys = some d.frame := by
  induction xs generalizing c ys with
  | nil => rw [run] at hit; cases hit; rfl
  | cons i xs ih =>
    rw [run] at hit
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact Owner.Target.cat step (ih tail)

-- 回放只看当前游标和指令，截断路径不会改变已选出的槽。
theorem run_prefix {c d : Cursor} {xs ys zs} (hit : run c xs = some (d,ys)) (pre : zs <+: xs) :
    ∃ m vs, run c zs = some (m,vs) ∧ vs <+: ys := by
  obtain ⟨tail,rfl⟩ := pre
  induction zs generalizing c ys with
  | nil => exact ⟨c,[],rfl,ys,rfl⟩
  | cons i zs ih =>
    rw [List.cons_append,run] at hit
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,more,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨m,vs,first,rest,rfl⟩ := ih more
    exact ⟨m,select c i :: vs,by simp [run,step,first],rest,rfl⟩

-- 顶层没有外部循环目标，所有目的地对应的名字集合都为空。
-- 这样可直接处理有限前缀的结构补全，无须从控制流中反推补全的出口种类。
theorem checked_any {p xs dest'} (ok : check p = true) (path : Path p xs dest') :
    ∃ d ys, run {} xs = some (d,ys) ∧ (E.Program.block ys).check = some (.block ys) := by
  obtain ⟨d,ys,hit,_,out⟩ := follows path (check_domain ok) {} (fun _ _ => rfl) rfl
  have names : domain d.frame = domain Owner.Frame.start := by
    cases dest' with
    | none => exact out
    | some e => cases e <;> exact out
  have empty : d.frame = Owner.Frame.start := by
    apply Owner.Frame.same_frame _ (by simp)
    funext x
    have absent : (d.frame.env x).isSome = false := congrFun names x
    change d.frame.env x = none
    simpa using absent
  have adv := advance hit
  rw [empty] at adv
  have pass : (E.Program.block ys).check = some (.block ys) := by
    apply E.Program.check_iff.mpr
    simp [E.build,show Owner.Frame.start.advance ys = some Owner.Frame.start from adv]
  exact ⟨d,ys,hit,pass⟩

theorem witness {p xs} (ok : check p = true) (path : Path p xs (some .returned)) :
    ∃ d ys, run {} xs = some (d,ys) ∧ (E.Program.block ys).check = some (.block ys) :=
  checked_any ok path

theorem checked {p xs} (ok : check p = true) (path : Path p xs (some .returned)) :
    ∃ d ys, run {} xs = some (d,ys) ∧ (E.check [] (.part (.core (.block ys)))).isSome = true ∧
      Owner.ClosedRun ys := by
  obtain ⟨d,ys,hit,pass⟩ := witness ok path
  exact ⟨d,ys,hit,core_checked (by rw [pass];rfl),E.Program.closed pass .done⟩

theorem prefix_safe {p xs d ys zs} (ok : check p = true) (path : Path p xs (some .returned))
    (hit : run {} xs = some (d,ys)) (pre : zs <+: ys) :
    Owner.SafeRun zs := by
  obtain ⟨_,_,other,pass⟩ := witness ok path
  rw [hit] at other
  cases other
  exact E.Program.safe_prefix pass .done pre

end Accord.Projection.Replay
