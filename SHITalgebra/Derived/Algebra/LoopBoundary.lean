import SHITalgebra.Derived.Algebra.DelayJoin

/-! 从可观察的第一次继续循环中提取整槽片段中所有通过 E 的写法都满足的回边条件。 -/
namespace SHITalgebra.E.Paths
open Owner

variable {p a : Code} {f m g : State} {t u : Trace} {xs ys : List Instr}

/-- 跟踪到第一次进入循环体。一个合法循环体必须在后面某次测试前恢复入口。
    此处尚不知道循环嵌套关系，故允许任选其后的一次测试。 -/
private def FirstRound (f : State) : Trace → State → Prop
  | [], g => f = g
  | .step i :: t, g => ∃ m, f.advance [i] = some m ∧ FirstRound m t g
  | .choose _ :: t, g | .test false :: t, g => FirstRound f t g
  | .test true :: t, _ =>
    ∃ body b rest, t = body ++ (.test b :: rest) ∧ f.advance (ops body) = some f

private theorem FirstRound.append (x : FirstRound f t m) (y : FirstRound m u g) :
    FirstRound f (t ++ u) g := by
  induction t generalizing f with
  | nil => change f = m at x; exact x.symm ▸ y
  | cons e t ih =>
    cases e with
    | step i =>
      obtain ⟨n,hit,h⟩ := x
      exact ⟨n,hit,ih h⟩
    | choose => exact ih x
    | test b =>
      cases b
      · exact ih x
      · obtain ⟨body,b,rest,rfl,hit⟩ := x
        exact ⟨body,b,rest ++ u,List.append_assoc ..,hit⟩

private theorem before :
    FirstRound f (xs.map Event.step ++ t) g ↔
      ∃ m, f.advance xs = some m ∧ FirstRound m t g := by
  induction xs generalizing f with
  | nil =>
    simp only [List.map_nil,List.nil_append,show Frame.advance f [] = some f from rfl,
      Option.some.injEq,exists_eq_left']
  | cons i xs ih =>
    rw [List.map_cons,List.cons_append,FirstRound]
    constructor
    · rintro ⟨u,one,next⟩
      obtain ⟨v,more,last⟩ := ih.mp next
      exact ⟨v,(split (xs := [i])).mpr ⟨u,one,more⟩,last⟩
    · rintro ⟨v,hit,last⟩
      obtain ⟨u,one,more⟩ := (split (xs := [i]) (ys := xs)).mp hit
      exact ⟨u,one,ih.mpr ⟨v,more,last⟩⟩

private theorem first_round (ok : Member f (emit p) g) (path : Path p t) :
    FirstRound f t g := by
  induction path generalizing f g with
  | @block xs =>
    rw [← List.append_nil (xs.map Event.step),before]
    exact ⟨g,block_iff.mp ok,rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨_,x,y⟩ := seq_iff.mp ok
    exact (ih x).append (jh y)
  | left _ ih => exact ih (branch_iff.mp ok).1
  | right _ ih => exact ih (branch_iff.mp ok).2
  | stop => exact (loop_iff.mp ok).1
  | @again _ xs ys x y _ _ =>
    have hit := total_end.mp (direct.mp (loop_iff.mp ok).2).1 x
    cases y with
    | stop => exact ⟨xs,false,[],rfl,hit⟩
    | again => exact ⟨xs,true,_,rfl,hit⟩

private theorem find_test {b : Bool} :
    xs.map Event.step ++ (.test false :: ys.map Event.step) = t ++ (.test b :: u) →
    t = xs.map Event.step := by
  induction xs generalizing t with
  | nil =>
    cases t with
    | nil => exact fun _ => rfl
    | cons e t =>
      intro eq
      have after := (List.cons.inj eq).2
      have mem : Event.test b ∈ ys.map Event.step := after.symm ▸ List.mem_append_right t List.mem_cons_self
      simp at mem
  | cons i xs ih =>
    cases t with
    | nil => intro eq; cases eq
    | cons e t =>
      intro eq
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      exact congrArg _ (ih tail)

/-- 唯一一对循环测试之间只能出现把名字表映回自身的指令。
    不需要知道目标程序的块边界、顺序括号或内部循环结构。 -/
theorem single_round {zs : List Instr} (ok : Accepted p)
    (path : Path p (xs.map Event.step ++ (.test true ::
      (ys.map Event.step ++ (.test false :: zs.map Event.step))))) :
    ∃ m, Frame.start.advance xs = some m ∧ m.advance ys = some m := by
  obtain ⟨m,init,h⟩ := before.mp (first_round (accepted_iff.mp ok) path)
  obtain ⟨_,_,_,eq,hit⟩ := h
  rw [find_test eq,ops_block] at hit
  exact ⟨m,init,hit⟩

/-- 去掉控制标记后比较完整资源指令序列的集合。 -/
def SameOps (p q : Code) : Prop :=
  ∀ xs, Observe (plan p) xs true ↔ Observe (plan q) xs true

theorem Same.toOps {q : Code} (h : Same p q) : SameOps p q := by
  intro xs
  rw [observe_iff,observe_iff]
  exact exists_congr fun t => and_congr_left fun _ => h t

theorem closed_plan : Closed p ↔ ∀ xs, Observe (plan p) xs true → ClosedRun xs := by
  constructor
  · intro h xs seen
    obtain ⟨_,path,rfl⟩ := observe_iff.mp seen
    exact h path
  · exact fun h _ path => h _ path.observe

theorem SameOps.closed_iff {q : Code} (h : SameOps p q) : Closed p ↔ Closed q := by
  rw [closed_plan,closed_plan]
  exact forall_congr' fun xs => imp_congr (h xs) Iff.rfl

/-- 每两轮一起走，末端可单走一轮。只用原来的顺序、分支和循环。 -/
def paired (a b : Code) : Code :=
  .seq (.loop (.seq a a)) (.branch b (.seq a b))

variable {l r : Plan}

private theorem unseq (h : Observe (.seq l r) xs true) :
    ∃ ys zs, Observe l ys true ∧ Observe r zs true ∧ xs = ys ++ zs := by
  cases h with
  | next x y => exact ⟨_,_,x,y,rfl⟩

private theorem group_rounds (x : Observe (.loop l) xs true) (y : Observe r ys true) :
    let target := Plan.seq (.loop (.seq l l)) (.branch r (.seq l r))
    Observe target (xs ++ ys) true ∧
      ∀ {zs}, Observe l zs true → Observe target (zs ++ (xs ++ ys)) true := by
  generalize eq : Plan.loop l = q at x
  generalize done : true = full at x
  induction x <;> cases eq <;> cases done
  · exact ⟨.next .stop (.left y),fun z => .next (xs := []) .stop (.right (.next z y))⟩
  · rename_i first _ _ ih
    obtain ⟨tail,odd⟩ := ih rfl rfl
    rw [List.append_assoc]
    refine ⟨odd first,?_⟩
    intro zs more
    obtain ⟨_,_,pairs,last,eq⟩ := unseq tail
    rw [eq]
    simpa only [List.append_assoc] using Observe.next (.again (.next more first) pairs) last

private theorem split_rounds (x : Observe (.loop (.seq l l)) xs true)
    (y : Observe (.branch r (.seq l r)) ys true) :
    Observe (.seq (.loop l) r) (xs ++ ys) true := by
  generalize eq : Plan.loop (.seq l l) = q at x
  generalize done : true = full at x
  induction x <;> cases eq <;> cases done
  · cases y with
    | left last => exact .next .stop last
    | right one =>
      cases one with
      | next first last =>
        simpa only [List.nil_append,List.append_nil] using Observe.next (.again first .stop) last
  · rename_i pair _ _ ih
    cases pair with
    | next one two =>
      obtain ⟨_,_,tail,last,eq⟩ := unseq (ih rfl rfl)
      rw [List.append_assoc (_ ++ _),eq]
      simpa only [List.append_assoc] using Observe.next (.again one (.again two tail)) last

theorem paired_ops {b : Code} : SameOps (.seq (.loop a) b) (paired a b) := by
  intro xs
  simp only [paired,plan]
  constructor
  · intro x
    cases x with
    | next h k => exact (group_rounds h k).1
  · intro x
    cases x with
    | next h k => exact split_rounds h k

theorem SameOps.after {b c : Code} (eq : SameOps b c) : SameOps (.seq a b) (.seq a c) := by
  intro xs
  simp only [plan]
  constructor
  · intro x
    cases x with
    | next h k => exact .next h ((eq _).mp k)
  · intro x
    cases x with
    | next h k => exact .next h ((eq _).mpr k)

end SHITalgebra.E.Paths
