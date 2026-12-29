import SHITalgebra.Core.E.DepPartial
import SHITalgebra.Derived.Algebra.ExtraLinks

/-! 外层补入 c → p 时，检查每个 F p 之前是否必经 F c。
先按 Move 更新名字映射，再按解析出的槽号核对释放事件。 -/
namespace SHITalgebra.E.Dep.Flow.ReleaseOrder
open Owner

structure Summary where
  must : List Slot := []
  sites : List (Slot × List Slot) := []

def allows (d : Summary) (c p : Slot) : Bool :=
  d.sites.all fun e => e.1 != p || e.2.contains c

def seq (a b : Summary) : Summary :=
  ⟨a.must ++ b.must,a.sites ++ b.sites.map fun e => (e.1,a.must ++ e.2)⟩

def branch (a b : Summary) : Summary :=
  ⟨a.must.filter b.must.contains,a.sites ++ b.sites⟩

-- 可能执行零轮，不能把循环体的必经释放传到后面。
def loop (d : Summary) : Summary := ⟨[],d.sites⟩

variable {a b : Summary} {c p : Slot} {full : Bool}

theorem allows_iff : allows a c p = true ↔ ∀ xs, (p,xs) ∈ a.sites → c ∈ xs := by
  simp only [allows,List.all_eq_true,Prod.forall,Bool.or_eq_true,bne_iff_ne,
    List.contains_iff_mem]
  grind

theorem seq_iff : allows (seq a b) c p = true ↔
    allows a c p = true ∧ (c ∈ a.must ∨ allows b c p = true) := by
  by_cases mem : c ∈ a.must <;> simp [allows,seq,List.all_map,Function.comp_def,mem]

theorem branch_iff : allows (branch a b) c p = true ↔
    allows a c p = true ∧ allows b c p = true := by
  simp [allows,branch]

-- 观察可以在任一步结束。对每个允许补入的依赖，若子槽尚未释放，
-- 则父槽也不能释放。只有完整观察才要求所有必经释放都出现。
def Valid (a : Summary) (ops : List Op) (full : Bool) : Prop :=
  (∀ ⦃c p⦄, allows a c p = true → Op.use (.slot c) .free ∉ ops →
    Op.use (.slot p) .free ∉ ops) ∧
  (full = true → ∀ c ∈ a.must, Op.use (.slot c) .free ∈ ops)

variable {us vs : List Op}

private theorem Valid.thenRun (l : Valid a us true) (r : Valid b vs full) :
    Valid (seq a b) (us ++ vs) full := by
  constructor
  · intro c p pass keep
    obtain ⟨left,right⟩ := seq_iff.mp pass
    obtain ⟨first,last⟩ := not_or.mp (mt List.mem_append.mpr keep)
    have next := right.resolve_left fun mem => first (l.2 rfl c mem)
    exact List.not_mem_append (l.1 left first) (r.1 next last)
  · intro done c mem
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp (l.2 rfl c) (r.2 done c))

private theorem Valid.cut (l : Valid a us false) : Valid (seq a b) us false :=
  ⟨fun _ _ pass => l.1 (seq_iff.mp pass).1,by simp⟩

private theorem Valid.left (l : Valid a us full) : Valid (branch a b) us full :=
  ⟨fun _ _ pass => l.1 (branch_iff.mp pass).1,
    fun done c mem => l.2 done c (List.mem_filter.mp mem).1⟩

private theorem Valid.right (r : Valid b us full) : Valid (branch a b) us full :=
  ⟨fun _ _ pass => r.1 (branch_iff.mp pass).2,
    fun done c mem => r.2 done c (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)⟩

def single : List Op → Summary
  | [.use (.slot s) .free] => ⟨[s],[(s,[])]⟩
  | _ => {}

def scan (e : Env) : List Instr → Summary
  | [] => {}
  | i :: rest =>
    match resolve e i with
    | none => {}
    | some (f,ops) => seq (single ops) (scan f rest)

variable {e f g : Env} {xs ys : List Instr} {q r : Plan}

private theorem one {i : Instr} (found : resolve e i = some (f,us)) :
    Valid (single us) us true := by
  cases i with
  | create =>
    simp [resolve] at found
    rw [← found.2.2]
    simp [Valid,single]
  | move =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp found
    split at next <;> cases next
    simp [Valid,single]
  | read | write =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp found
    cases done
    simp [Valid,single]
  | free =>
    obtain ⟨s,_,done⟩ := Option.bind_eq_some_iff.mp found
    cases done
    simp [Valid,single,allows]
    exact fun _ _ ne _ => Ne.symm ne

private theorem scanned (ran : lower e xs = some (g,us))
    (flag : full = true → ys = []) : Valid (scan e (xs ++ ys)) us full := by
  induction xs generalizing e us with
  | nil =>
    cases ran
    cases full <;> simp_all [Valid,scan]
  | cons i xs ih =>
    obtain ⟨⟨_,_⟩,res,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [List.cons_append,scan,res]
    exact (one res).thenRun (ih rest)

-- 此处只要求名字解析成功。存活性、权限和执行结果由 E 的其他检查负责。
def Tracks (a : Summary) (e f : Env) (q : Plan) : Prop :=
  ∀ ⦃xs full g ops⦄, Observe q xs full →
    lower e xs = some (g,ops) → Valid a ops full ∧ (full = true → g = f)

theorem block {t u : Table} (pass : evalWith Table.step e t xs = some (f,u)) :
    Tracks (scan e xs) e f (.block xs) := by
  intro trace done g ops seen ran
  cases seen with
  | cut pre =>
    obtain ⟨tail,rfl⟩ := pre
    exact ⟨scanned ran (by simp),by simp⟩
  | done =>
    refine ⟨by simpa using scanned (ys := []) (full := true) ran (by simp),?_⟩
    simp [evalWith,ran,Option.bind_eq_some_iff] at pass
    grind

private theorem split_lower (ran : lower e (xs ++ ys) = some (g,us)) :
    ∃ f a b, lower e xs = some (f,a) ∧ lower f ys = some (g,b) ∧ us = a ++ b := by
  rw [lower_append] at ran
  obtain ⟨⟨f,a⟩,first,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,b⟩,second,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨f,a,b,first,second,rfl⟩

theorem Tracks.chain (l : Tracks a e f q) (r' : Tracks b f g r) :
    Tracks (seq a b) e g (.seq q r) := by
  intro trace done out ops seen ran
  cases seen with
  | first pre => exact ⟨(l pre ran).1.cut,by simp⟩
  | next first last =>
    obtain ⟨_,_,_,one,two,rfl⟩ := split_lower ran
    obtain ⟨left,eq⟩ := l first one
    cases eq rfl
    obtain ⟨right,outEq⟩ := r' last two
    exact ⟨left.thenRun right,outEq⟩

theorem Tracks.choice (l : Tracks a e f q) (r' : Tracks b e f r) :
    Tracks (branch a b) e f (.branch q r) := by
  intro trace done out ops seen ran
  cases seen with
  | left path => exact ⟨(l path ran).1.left,(l path ran).2⟩
  | right path => exact ⟨(r' path ran).1.right,(r' path ran).2⟩

theorem Tracks.repeatable (body : Tracks a e e q) : Tracks (loop a) e e (.loop q) := by
  intro trace done out ops seen ran
  generalize eq : Plan.loop q = w at seen
  induction seen generalizing ops <;> cases eq
  · cases ran; simp [Valid,loop]
  · rename_i pre _
    exact ⟨⟨(body pre ran).1.1,by simp [loop]⟩,by simp⟩
  · rename_i first _ _ ih
    obtain ⟨_,_,_,one,two,rfl⟩ := split_lower ran
    obtain ⟨left,eq⟩ := body first one
    cases eq rfl
    obtain ⟨right,outEq⟩ := ih two rfl
    have both := left.thenRun right
    exact ⟨⟨fun _ _ ok => both.1 (seq_iff.mpr ⟨ok,.inr ok⟩),by simp [loop]⟩,outEq⟩

-- 两端入口都存活时，释放顺序摘要直接给出新增依赖的连续性。
theorem Tracks.kept {t u : Table} (order : Tracks a e f q) (seen : Observe q xs full)
    (typed : evalWith Table.step e t xs = some (g,u))
    (child : t.live c = true) (parent : t.live p = true) (allowed : allows a c p = true)
    (keep : Renew.LiveThrough e t c xs) : Renew.LiveThrough e t p xs := by
  obtain ⟨⟨_,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact (liveThrough_iff_noFree typed lo parent).mpr
    ((order seen lo).1.1 allowed ((liveThrough_iff_noFree typed lo child).mp keep))

-- 对接已有的整槽清理计划。移动只影响解析结果，最终比较槽号。
private def ofOps : List Op → Summary
  | [] => {}
  | op :: rest => seq (single [op]) (ofOps rest)

private theorem lowered {ops : List Op} (pass : lower e xs = some (f,ops)) :
    scan e xs = ofOps ops := by
  induction xs generalizing e ops with
  | nil => cases pass; rfl
  | cons i xs ih =>
    obtain ⟨⟨_,os⟩,res,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_⟩,tail,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    rw [scan,res]
    have short : os = [] ∨ ∃ a, os = [a] := by
      cases i <;> simp [resolve,Option.bind_eq_some_iff] at res <;> grind
    simp only [ih tail]
    rcases short with rfl | ⟨a,rfl⟩
    · simp [single,seq]
    · rfl

private theorem cleanup {slots : List Slot} (nodup : slots.Nodup)
    (covered : p ∈ slots → c ∈ slots) :
    allows (ofOps (Bundle.frees slots)) c p = true ↔ Partial.Legal [(c,p)] slots := by
  induction slots with
  | nil => simp [Bundle.frees,ofOps,allows,Partial.Legal]
  | cons x slots ih =>
    change allows (seq (single [.use (.slot x) .free]) (ofOps (Bundle.frees slots))) c p = true ↔ _
    rw [seq_iff]
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    simp only [Partial.Legal,List.pairwise_cons,Prod.mk.injEq,
      List.mem_cons] at covered ih ⊢
    have head : allows (single [.use (.slot x) .free]) c p = true ↔ x ≠ p := by
      simp [single,allows]
    rw [head]
    simp only [single,List.mem_singleton]
    by_cases hit : c = x
    · subst c
      have pair : slots.Pairwise (fun a b => ¬(b = x ∧ a = p)) :=
        nd.imp_of_mem fun _ _ _ => by grind
      grind
    · grind

theorem legal_iff {slots : List Slot} (pass : lower e xs = some (f,Bundle.frees slots))
    (nodup : slots.Nodup) (covered : p ∈ slots → c ∈ slots) :
    allows (scan e xs) c p = true ↔ Partial.Legal [(c,p)] slots := by
  rw [lowered pass]
  exact cleanup nodup covered

def guarantees (d : Summary) : Set (Slot × Slot) :=
  {e | allows d e.1 e.2 = true}

def demands (s : Renew.Cursor) : Set (Slot × Slot) := (obligations s).1

-- 清理调度器对整张边表的判定，也可看成同一个集合包含。
theorem cleanup_iff {s : Renew.Cursor} {e f : Env} {xs : List Instr} {slots : List Slot}
    (pass : lower e xs = some (f,Bundle.frees slots)) (nd : slots.Nodup)
    (covered : ∀ ⦃c p⦄, (c,p) ∈ s.links → p ∈ slots → c ∈ slots) :
    Partial.Legal s.links slots ↔ demands s ⊆ guarantees (scan e xs) := by
  constructor
  · rintro legal ⟨c,p⟩ edge
    apply (legal_iff pass nd (covered edge)).mpr
    refine ⟨legal.1.imp ?_,?_⟩
    · intro x y ne h
      exact ne ((List.mem_singleton.mp h).symm ▸ (show (c,p) ∈ s.links from edge))
    · intro x hx h
      exact legal.2 x hx ((List.mem_singleton.mp h).symm ▸ (show (c,p) ∈ s.links from edge))
  · intro subset
    have each {c p} (mem : (c,p) ∈ s.links) : Partial.Legal [(c,p)] slots :=
      (legal_iff pass nd (covered mem)).mp (@subset (c,p) mem)
    constructor
    · apply List.pairwise_iff_forall_sublist.mpr
      intro p c before edge
      exact List.pairwise_iff_forall_sublist.mp (each edge).1 before (by simp)
    · intro x mem edge
      exact (each edge).2 x mem (by simp)

-- 由旧调度器实际生成的清理块满足所有入口依赖的先后要求。
theorem emitted {before whole : Code} (pass : Partial.finish before = some whole) :
    ∃ out ops, build emptyState before = some out ∧ whole = .seq before (.block ops) ∧
      ∀ ⦃c p⦄, (c,p) ∈ out.links →
        allows (scan out.frame.env (ops.map Renew.Cmd.instr)) c p = true := by
  obtain ⟨out,ops,last,slots,base,eq,lo,live,legal⟩ := Partial.emitted pass
  have ok := (verified empty_ok base).1
  refine ⟨out,ops,base,eq,?_⟩
  have covers := (cleanup_iff (s := out) lo live.1
    (fun c _ edge _ => (live.2 c).mpr (ok.current edge))).mp legal
  exact fun c p edge => @covers (c,p) edge

end SHITalgebra.E.Dep.Flow.ReleaseOrder
