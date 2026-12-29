import SHITalgebra.Derived.Algebra.PathComplete

/-! 推迟分支汇合。把后段送入分支内部，保留循环回边，不展开循环。 -/
namespace SHITalgebra.E.Paths
open Owner

variable {p q a b c k : Code} {f g : State} {t : Trace}

/-- 完整轨迹逐个事件相等。也可在任意事件处停止观察。 -/
def Same (p q : Code) : Prop := ∀ t, Path p t ↔ Path q t

def Starts (p : Code) (t : Trace) : Prop := ∃ u, Path p (t ++ u)

theorem Same.starts (h : Same p q) : Starts p t ↔ Starts q t :=
  exists_congr fun _ => h _

theorem Closed.prefix_safe (h : Closed p) (seen : Starts p t) : SafeRun (ops t) := by
  obtain ⟨u,path⟩ := seen
  obtain ⟨_,run⟩ := closedRun_iff.mp (h path)
  rw [ops_append,Owner.run,eval_append] at run
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp run
  exact safeRun_iff.mpr (Option.isSome_iff_exists.mpr ⟨_,first⟩)

private theorem through_loop (h : ∀ t, Path a t → Path b t) (path : Path (.loop a) t) :
    Path (.loop b) t := by
  generalize eq : Code.loop a = p at path
  induction path <;> cases eq
  · exact .stop
  · rename_i x _ _ ih
    exact .again (h _ x) (ih rfl)

private theorem Same.loop (h : Same a b) : Same (.loop a) (.loop b) :=
  fun _ => ⟨through_loop (fun _ => (h _).mp),through_loop (fun _ => (h _).mpr)⟩

private theorem Same.seq (h : Same a b) (l : Same p q) : Same (.seq a p) (.seq b q) := by
  intro t
  constructor <;> intro path <;> cases path with
  | seq x y =>
    first
    | exact .seq ((h _).mp x) ((l _).mp y)
    | exact .seq ((h _).mpr x) ((l _).mpr y)

private theorem assoc : Same (.seq a (.seq b c)) (.seq (.seq a b) c) := by
  intro t
  constructor
  · intro x
    cases x with
    | seq first tail =>
      cases tail with
      | seq y z => simpa only [List.append_assoc] using Path.seq (.seq first y) z
  · intro x
    cases x with
    | seq head z =>
      cases head with
      | seq x y => simpa only [List.append_assoc] using Path.seq x (.seq y z)

private theorem idle : Same (.seq p (.block [])) p := by
  intro t
  constructor
  · intro x
    cases x with
    | seq first tail =>
      cases tail
      simpa using first
  · intro x
    simpa using Path.seq x (Path.block (xs := []))

/-- 只有分支复制后段。块和循环都把后段留在原位置。 -/
def push : Code → Code → Code
  | .block xs, k => .seq (.block xs) k
  | .seq a b, k => push a (push b k)
  | .branch a b, k => .branch (push a k) (push b k)
  | .loop a, k => .seq (.loop (push a (.block []))) k

def normalize (p : Code) : Code := push p (.block [])

theorem push_paths : Same (push p k) (.seq p k) := by
  induction p generalizing k with
  | block => exact fun _ => Iff.rfl
  | seq a b ih jh =>
    intro t
    rw [push,ih,Same.seq (fun _ => Iff.rfl) jh,assoc]
  | branch a b ih jh =>
    intro t
    rw [push]
    constructor
    · intro x
      cases x with
      | left l =>
        cases (ih _).mp l with
        | seq x y => exact .seq (.left x) y
      | right r =>
        cases (jh _).mp r with
        | seq x y => exact .seq (.right x) y
    · intro x
      cases x with
      | seq first tail =>
        cases first with
        | left l => exact .left ((ih _).mpr (.seq l tail))
        | right r => exact .right ((jh _).mpr (.seq r tail))
  | loop a ih =>
    exact Same.seq (Same.loop fun t => (ih t).trans (idle t)) (fun _ => Iff.rfl)

theorem normalize_paths : Same (normalize p) p :=
  fun t => (push_paths t).trans (idle t)

private theorem empty_iff : Member f (emit (.block [])) g ↔ f = g := by
  rw [emit,block_iff]
  change some f = some g ↔ _
  exact Option.some.injEq _ _ |>.to_iff

theorem push_iff : Member f (emit (push p k)) g ↔
    Spec false f p (fun m => Member m (emit k) g) := by
  induction p generalizing f g k with
  | block => rw [push,emit,seq_iff,spec_block]; simp only [emit,block_iff]
  | seq a b ih jh =>
    rw [push,ih,spec_seq]
    simp only [jh,Bool.false_eq_true,false_implies,and_true]
  | branch a b ih jh => rw [push,emit,branch_iff,spec_branch,ih,jh]
  | loop a ih =>
    rw [push,emit,seq_iff,spec_loop,emit]
    simp only [loop_iff,ih,empty_iff]
    constructor
    · rintro ⟨_,⟨rfl,body⟩,tail⟩
      exact ⟨tail,body⟩
    · rintro ⟨tail,body⟩
      exact ⟨f,⟨rfl,body⟩,tail⟩

theorem normalize_iff : Accepted (normalize p) ↔ Closed p ∧ Joins false Frame.start p := by
  rw [accepted_iff,normalize,push_iff]
  simp only [empty_iff,top]

/-- 检查器实际返回的计划恰好覆盖源程序所有完整指令序列。 -/
theorem certified (closed : Closed p) (fixed : Joins false Frame.start p) :
    ∃ out q, E.check [] (.part (.core (emit (normalize p)))) = some (out,q) ∧
      ∀ xs, Observe q xs true ↔ ∃ t, Path p t ∧ ops t = xs := by
  obtain ⟨out,ok⟩ := checked_plan (normalize_iff.mpr ⟨closed,fixed⟩)
  refine ⟨out,_,ok,fun xs => observe_iff.trans ?_⟩
  exact exists_congr fun t => and_congr_left fun _ => normalize_paths t

def LoopFree : Code → Prop
  | .block _ => True
  | .seq a b | .branch a b => LoopFree a ∧ LoopFree b
  | .loop _ => False

theorem loopFree_iff (h : LoopFree p) : Accepted (normalize p) ↔ Closed p := by
  rw [normalize_iff]
  suffices ∀ f, Joins false f p from and_iff_left (this _)
  induction p with
  | block => exact fun _ => trivial
  | loop => contradiction
  | branch _ _ ih jh => exact fun f => ⟨ih h.1 f,jh h.2 f⟩
  | seq _ _ ih jh => exact fun f => ⟨ih h.1 f,fun m _ => jh h.2 m,by simp⟩

/-- 对给定边界内任意源程序构造见证。固定循环入口，分支出口无需事先对齐。 -/
theorem expressive (fixed : Joins false Frame.start p) :
    Closed p ↔ ∃ q, Same q p ∧ Accepted q := by
  constructor
  · exact fun h => ⟨_,normalize_paths,normalize_iff.mpr ⟨h,fixed⟩⟩
  · rintro ⟨q,equiv,pass⟩ t path
    exact (direct_iff.mp pass).1 ((equiv t).mpr path)

/-- 独立核对循环的路径安全。允许多张入口表，只要每轮之后仍满足同一谓词。 -/
theorem loop_invariant {inv : State → Prop} (init : inv f)
    (step : ∀ m, inv m → Total m a inv) : Total f (.loop a) inv := by
  intro t path
  generalize eq : Code.loop a = p at path
  induction path generalizing f <;> cases eq
  · exact ⟨f,rfl,init⟩
  · rename_i xs ys x _ _ ih
    obtain ⟨m,left,hold⟩ := step f init x
    obtain ⟨n,right,last⟩ := ih hold rfl
    refine ⟨n,?_,last⟩
    change f.advance (ops (xs ++ ys)) = some n
    rw [ops_append,split]
    exact ⟨m,left,right⟩

theorem Total.seq {pre post : State → Prop} (first : Total f a pre)
    (tail : ∀ m, pre m → Total m b post) : Total f (.seq a b) post := by
  intro t path
  cases path with
  | seq x y =>
    obtain ⟨m,left,hold⟩ := first x
    obtain ⟨n,right,last⟩ := tail m hold y
    exact ⟨n,by rw [ops_append,split]; exact ⟨m,left,right⟩,last⟩

/-- 两轮恢复入口且任一相位都能安全收尾，则任意有限轮均安全。
    辅助程序只提供不变量的证据，不把其控制选择视为原轨迹。 -/
theorem two_phase (ok : Accepted (.seq p (.seq (.loop (.seq a a)) (.branch b (.seq a b))))) :
    Closed (.seq p (.seq (.loop a) b)) := by
  simp only [accepted_iff,emit] at ok
  obtain ⟨u,setup,more⟩ := seq_iff.mp ok
  obtain ⟨_,both,tail⟩ := seq_iff.mp more
  obtain ⟨rfl,pair⟩ := loop_iff.mp both
  obtain ⟨v,uv,vu⟩ := seq_iff.mp pair
  obtain ⟨outU,next⟩ := branch_iff.mp tail
  obtain ⟨w,uw,outW⟩ := seq_iff.mp next
  have eq : v = w := by
    obtain ⟨_,path⟩ := inhabited a
    exact Option.some.inj ((total_end.mp (direct.mp uv).1 path).symm.trans
      (total_end.mp (direct.mp uw).1 path))
  subst w
  let inv := fun f => f = u ∨ f = v
  have step : ∀ f, inv f → Total f a inv := by
    rintro _ (rfl | rfl) t path
    · exact ⟨_,total_end.mp (direct.mp uv).1 path,Or.inr rfl⟩
    · exact ⟨_,total_end.mp (direct.mp vu).1 path,Or.inl rfl⟩
  have done : ∀ f, inv f → Total f b (· = Frame.start) := by
    rintro _ (rfl | rfl)
    · exact (direct.mp outU).1
    · exact (direct.mp outW).1
  have all := (direct.mp setup).1.seq (b := .seq (.loop a) b) (post := (· = Frame.start))
    (fun _ eq => (loop_invariant (Or.inl eq) step).seq done)
  simpa only [total_end,Frame.start_iff,Closed,closedRun_iff] using all

end SHITalgebra.E.Paths
