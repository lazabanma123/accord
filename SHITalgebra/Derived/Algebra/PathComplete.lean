import SHITalgebra.Core.E.Check

/-! 整槽控制流的有限轨迹。选择由外界给定，保留每个选择与读写、分配、移交、
释放的交错顺序。安全条件直接看参考堆，不调用 E 检查器。 -/
namespace SHITalgebra.E.Paths
open Owner

inductive Code where
  | block (xs : List Instr)
  | seq (a b : Code)
  | branch (a b : Code)
  | loop (body : Code)

inductive Event where
  | step (i : Instr)
  | choose (left : Bool)
  | test (again : Bool)

abbrev Trace := List Event

inductive Path : Code → Trace → Prop where
  | block : Path (.block xs) (xs.map Event.step)
  | seq : Path a xs → Path b ys → Path (.seq a b) (xs ++ ys)
  | left : Path a xs → Path (.branch a b) (.choose true :: xs)
  | right : Path b xs → Path (.branch a b) (.choose false :: xs)
  | stop : Path (.loop a) [.test false]
  | again : Path a xs → Path (.loop a) ys → Path (.loop a) (.test true :: (xs ++ ys))

def ops (t : Trace) : List Instr :=
  t.filterMap fun e => match e with
    | .step i => some i
    | _ => none

@[simp] theorem ops_block (xs : List Instr) : ops (xs.map Event.step) = xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (i :: ·) ih

@[simp] theorem ops_append (xs ys : Trace) : ops (xs ++ ys) = ops xs ++ ops ys :=
  List.filterMap_append

def Closed (p : Code) : Prop := ∀ ⦃t⦄, Path p t → Owner.ClosedRun (ops t)

def emit : Code → Program
  | .block xs => .block xs
  | .seq a b => .seq (emit a) (emit b)
  | .branch a b => .branch (emit a) (emit b)
  | .loop a => .loop (emit a)

def Accepted (p : Code) : Prop :=
  (E.check [] (.part (.core (emit p)))).isSome = true

variable {p a b : Code} {f g m : State} {xs ys : List Instr} {t : Trace}

theorem inhabited (p : Code) : ∃ t, Path p t := by
  induction p with
  | block => exact ⟨_,.block⟩
  | seq _ _ ih jh =>
    obtain ⟨_,x⟩ := ih
    obtain ⟨_,y⟩ := jh
    exact ⟨_,.seq x y⟩
  | branch _ _ ih _ =>
    obtain ⟨_,x⟩ := ih
    exact ⟨_,.left x⟩
  | loop => exact ⟨_,.stop⟩

theorem accepted_iff : Accepted p ↔ Member Frame.start (emit p) Frame.start := by
  rw [Accepted,← Program.closed_iff,Option.isSome_iff_exists,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨c,q⟩,ok⟩
    exact ⟨q,core_iff.mp ⟨c,ok⟩⟩
  · rintro ⟨q,ok⟩
    obtain ⟨c,hit⟩ := (core_iff (host := [])).mpr ok
    exact ⟨_,hit⟩

theorem block_iff : Member f (.block xs) g ↔ f.advance xs = some g := by
  cases h : f.advance xs <;> simp [Member,build,h]

theorem split : f.advance (xs ++ ys) = some g ↔
    ∃ m, f.advance xs = some m ∧ m.advance ys = some g := by
  rw [Frame.advance_iff,eval_append]
  constructor
  · intro ok
    obtain ⟨⟨e,t⟩,first,next⟩ := Option.bind_eq_some_iff.mp ok
    unfold Frame.advance
    split
    · rename_i bad; simp [first] at bad
    · rename_i hit
      rw [first] at hit
      cases hit
      exact ⟨_,rfl,Frame.advance_iff.mpr next⟩
  · rintro ⟨m,first,next⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,Frame.advance_iff.mp first,Frame.advance_iff.mp next⟩

/-- Exit 只收集成功执行的出口。失败路径另由 Total 排除。 -/
def Exit (f : State) (p : Code) (m : State) : Prop :=
  ∃ t, Path p t ∧ f.advance (ops t) = some m

def Total (f : State) (p : Code) (k : State → Prop) : Prop :=
  ∀ ⦃t⦄, Path p t → ∃ m, f.advance (ops t) = some m ∧ k m

def Single (f : State) (p : Code) : Prop :=
  ∀ ⦃m n⦄, Exit f p m → Exit f p n → m = n

/-- 回边总要恢复入口。early 为真时，接后段之前还要求前段有唯一出口。
    这里只比较整槽所有者表，Frame [] 的相等由名字绑定唯一决定。 -/
def Joins (early : Bool) (f : State) : Code → Prop
  | .block _ => True
  | .seq a b => Joins early f a ∧ (∀ m, Exit f a m → Joins early m b) ∧
      (early = true → Single f a)
  | .branch a b => Joins early f a ∧ Joins early f b
  | .loop a => Joins early f a ∧ ∀ m, Exit f a m → m = f

def Spec (early : Bool) (f : State) (p : Code) (k : State → Prop) : Prop :=
  Total f p k ∧ Joins early f p

variable {early : Bool} {k : State → Prop}

theorem Total.post (h : Total f p k) (exit : Exit f p m) : k m := by
  obtain ⟨_,path,ok⟩ := exit
  obtain ⟨_,hit,last⟩ := h path
  cases ok.symm.trans hit
  exact last

theorem total_end : Total f p (· = g) ↔
    ∀ ⦃t⦄, Path p t → f.advance (ops t) = some g := by
  simp [Total]

theorem spec_block : Spec early f (.block xs) k ↔ ∃ m, f.advance xs = some m ∧ k m := by
  constructor
  · intro h
    simpa only [ops_block] using h.1 .block
  · intro h
    refine ⟨?_,trivial⟩
    intro t path
    cases path
    simpa only [ops_block] using h

theorem spec_branch : Spec early f (.branch a b) k ↔ Spec early f a k ∧ Spec early f b k := by
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨⟨fun t x => @h (.choose true :: t) (.left x),ha⟩,⟨fun t x => @h (.choose false :: t) (.right x),hb⟩⟩
  · rintro ⟨ha,hb⟩
    refine ⟨?_,ha.2,hb.2⟩
    intro t path
    cases path with
    | @left _ t _ x => exact @ha.1 t x
    | @right _ t _ x => exact @hb.1 t x

theorem spec_seq : Spec early f (.seq a b) k ↔
    Spec early f a (fun m => Spec early m b k) ∧ (early = true → Single f a) := by
  constructor
  · rintro ⟨h,ha,hb,one⟩
    refine ⟨⟨?_,ha⟩,one⟩
    intro xs first
    obtain ⟨_,tail⟩ := inhabited b
    obtain ⟨_,both,_⟩ := h (.seq first tail)
    rw [ops_append,split] at both
    obtain ⟨m,hit,_⟩ := both
    refine ⟨m,hit,?_,hb m ⟨_,first,hit⟩⟩
    intro ys next
    obtain ⟨n,run,last⟩ := h (.seq first next)
    rw [ops_append,split] at run
    obtain ⟨_,eq,done⟩ := run
    cases hit.symm.trans eq
    exact ⟨n,done,last⟩
  · rintro ⟨h,one⟩
    refine ⟨?_,h.2,fun _ e => (h.1.post e).2,one⟩
    intro t path
    cases path with
    | seq first next =>
      obtain ⟨m,left,tail⟩ := h.1 first
      obtain ⟨n,right,last⟩ := tail.1 next
      exact ⟨n,by rw [ops_append,split]; exact ⟨m,left,right⟩,last⟩

private theorem repeat_end (body : Total f a (· = f)) (path : Path (.loop a) t) :
    f.advance (ops t) = some f := by
  generalize eq : Code.loop a = p at path
  induction path <;> cases eq
  · rfl
  · rename_i xs ys x _ _ ih
    change f.advance (ops (xs ++ ys)) = some f
    rw [ops_append,split]
    exact ⟨f,total_end.mp body x,ih rfl⟩

theorem spec_loop : Spec early f (.loop a) k ↔ k f ∧ Spec early f a (· = f) := by
  constructor
  · rintro ⟨h,ha,fixed⟩
    refine ⟨h.post ⟨_,.stop,rfl⟩,?_,ha⟩
    intro xs path
    obtain ⟨m,ok,_⟩ := h (.again path .stop)
    change f.advance (ops (xs ++ [.test false])) = some m at ok
    rw [ops_append,show ops [.test false] = [] from rfl,List.append_nil] at ok
    exact ⟨m,ok,fixed m ⟨_,path,ok⟩⟩
  · rintro ⟨last,body⟩
    exact ⟨fun _ x => ⟨f,repeat_end body.1 x,last⟩,body.2,fun _ e => body.1.post e⟩

theorem top : Spec early Frame.start p (· = Frame.start) ↔ Closed p ∧ Joins early Frame.start p := by
  simp only [Spec,total_end,Frame.start_iff,Closed,closedRun_iff]

private theorem single_spec :
    Spec early f p k ∧ Single f p ↔ ∃ m, Spec early f p (· = m) ∧ k m := by
  constructor
  · rintro ⟨h,one⟩
    obtain ⟨_,x⟩ := inhabited p
    obtain ⟨m,hit,last⟩ := h.1 x
    refine ⟨m,⟨?_,h.2⟩,last⟩
    intro t path
    obtain ⟨n,run,_⟩ := h.1 path
    exact ⟨n,run,one ⟨_,path,run⟩ ⟨_,x,hit⟩⟩
  · rintro ⟨m,h,last⟩
    refine ⟨⟨fun _ x => ⟨m,total_end.mp h.1 x,last⟩,h.2⟩,?_⟩
    exact fun _ _ x y => (h.1.post x).trans (h.1.post y).symm

theorem direct : Member f (emit p) g ↔ Spec true f p (· = g) := by
  induction p generalizing f g with
  | block => simp [emit,block_iff,spec_block]
  | branch _ _ ih jh => rw [emit,branch_iff,spec_branch,ih,jh]
  | loop _ ih => rw [emit,loop_iff,spec_loop,ih]
  | seq _ _ ih jh =>
    rw [emit,seq_iff,spec_seq]
    simp only [true_implies,ih,jh,single_spec]

/-- 直接送入实际 E 入口。检查失败的原因恰好是某条路径不闭合，或某个汇合不相容。 -/
theorem direct_iff : Accepted p ↔ Closed p ∧ Joins true Frame.start p := by
  rw [accepted_iff,direct,top]

/-- 从实际检查返回的计划读回同一段控制流。 -/
def plan : Code → Plan
  | .block xs => .block xs
  | .seq a b => .seq (plan a) (plan b)
  | .branch a b => .branch (plan a) (plan b)
  | .loop a => .loop (plan a)

theorem build_plan (ok : Member f (emit p) g) : build f (emit p) = some (g,plan p) := by
  induction p generalizing f g with
  | block =>
    rw [emit,block_iff] at ok
    simp [emit,plan,build,ok]
  | seq _ _ ih jh =>
    obtain ⟨_,x,y⟩ := seq_iff.mp ok
    simp [emit,plan,build,ih x,jh y]
  | branch _ _ ih jh =>
    obtain ⟨x,y⟩ := branch_iff.mp ok
    simp [emit,plan,build,ih x,jh y,same]
  | loop _ ih =>
    obtain ⟨rfl,x⟩ := loop_iff.mp ok
    simp [emit,plan,build,ih x,same]

theorem checked_plan (ok : Accepted p) :
    ∃ out, E.check [] (.part (.core (emit p))) = some (out,plan p) :=
  core_iff.mpr (Program.check_iff.mpr (build_plan (accepted_iff.mp ok)))

theorem Path.observe (path : Path p t) : Observe (plan p) (ops t) true := by
  induction path with
  | block => rw [ops_block]; exact .done
  | seq _ _ ih jh => rw [ops_append]; exact .next ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | stop => exact .stop
  | @again _ xs ys _ _ ih jh =>
    change Observe _ (ops (xs ++ ys)) true
    rw [ops_append]
    exact .again ih jh

private theorem loop_path (lift : ∀ {xs}, Observe (plan a) xs true → ∃ t, Path a t ∧ ops t = xs)
    (seen : Observe (.loop (plan a)) xs true) : ∃ t, Path (.loop a) t ∧ ops t = xs := by
  generalize eq : Plan.loop (plan a) = q at seen
  generalize done : true = full at seen
  induction seen <;> cases eq <;> cases done
  · exact ⟨_,.stop,rfl⟩
  · rename_i first _ _ ih
    obtain ⟨x,hx,rfl⟩ := lift first
    obtain ⟨y,hy,rfl⟩ := ih rfl rfl
    exact ⟨_,.again hx hy,ops_append x y⟩

theorem observe_iff : Observe (plan p) xs true ↔ ∃ t, Path p t ∧ ops t = xs := by
  refine ⟨?_,fun ⟨_,path,eq⟩ => eq ▸ path.observe⟩
  intro seen
  induction p generalizing xs with
  | block =>
    rw [plan] at seen
    cases seen
    exact ⟨_,.block,ops_block _⟩
  | seq a b ih jh =>
    rw [plan] at seen
    cases seen with
    | next left right =>
      obtain ⟨x,hx,rfl⟩ := ih left
      obtain ⟨y,hy,rfl⟩ := jh right
      exact ⟨_,.seq hx hy,ops_append x y⟩
  | branch a b ih jh =>
    rw [plan] at seen
    cases seen with
    | left x =>
      obtain ⟨_,path,rfl⟩ := ih x
      exact ⟨_,.left path,rfl⟩
    | right x =>
      obtain ⟨_,path,rfl⟩ := jh x
      exact ⟨_,.right path,rfl⟩
  | loop a ih => exact loop_path (fun h => ih h) seen

end SHITalgebra.E.Paths
