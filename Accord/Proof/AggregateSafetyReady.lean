import Accord.Proof.AggregateSafetyAccess

/-! 聚合指令的局部可执行条件。字段的资源输入、目标名的空闲和活槽
    由 E 与权限检查提供。这里列出剩下的布局、普通值和任务条件。 -/
namespace Accord.Run.AggregateSafety
open SHITalgebra Projection NameBalance Acceptance Physical Lower

variable {root f g : Frame} {box s x : Nat} {ty : Ty}
    {fields : List (Nat × Ty)} {ms : List Passing}

def Success {α : Type} (r : Check α) := ∃ v, r = .ok v

private theorem subsequent {α β : Type} {m : Check α} {k : α → Check β} :
    Success (m >>= k) ↔ ∃ x, m = .ok x ∧ Success (k x) := by
  cases m <;> simp [Success,bind,Except.bind]

private theorem slot (h : Access.Valid ms f) :
    liveSlot f x = .ok s ↔ f.env x = some s := by
  refine ⟨fun ok => (live_ok ok).1,?_⟩
  intro found
  simp [liveSlot,found,h.live found]; rfl

/-- 外层明示的资源移交要求。占位无需访问物理槽。 -/
def CanPack (f : Frame) (s : Nat) (x : Nat) (ty : Ty) : Prop :=
  if ty.resource then
    ∀ j, f.env x = some j → j ≠ s ∧ j ≠ 0 ∧
      f.pending.any (fun (h,b) => h == j || b == some j) = false
  else (f.vars[x]?).isSome

def CanSeal (f : Frame) (box : Nat) (fields : List (Nat × Ty)) :=
  ∃ s, f.env box = some s ∧ s ∉ f.trees ∧ ∀ z ∈ fields, CanPack f s z.1 z.2

private structure Offered (ms : List Passing) (f : Frame) (fields : List (Nat × Ty)) : Prop where
  valid : Access.Valid ms f
  inputs : ∀ i ∈ ResultPorts.owners fields,
    (ResultPorts.owners fields).count i = 1 ∧ count f i = 1 ∧ canWrite ms i

private structure More (ms : List Passing) (fields : List (Nat × Ty)) (s : Nat)
    (f g : Frame) : Prop where
  out : Offered ms g fields
  same : ∀ z ∈ fields, CanPack f s z.1 z.2 ↔ CanPack g s z.1 z.2

private theorem next_pack (before : Offered ms f ((x,ty)::fields)) (valid : Access.Valid ms g)
    (env : ∀ i, i ≠ x ∨ ty.resource = false → g.env i = f.env i)
    (vac : ∀ i, i ≠ x ∨ ty.resource = false → g.vacant.count i = f.vacant.count i)
    (vars : g.vars = f.vars) (jobs : g.pending = f.pending)
    : More ms fields s f g := by
  have other (i) (mem : i ∈ ResultPorts.owners fields) :
      (i ≠ x ∨ ty.resource = false) ∧ (ResultPorts.owners fields).count i = 1 ∧
      count f i = 1 ∧ canWrite ms i := by
    have props := before.inputs i (by
      cases t : ty.resource <;> simp [ResultPorts.owners,t] at mem ⊢ <;> simp [mem])
    cases t : ty.resource
    · exact ⟨.inr rfl,by simpa [ResultPorts.owners,t] using props⟩
    · have neq : i ≠ x := by
        rintro rfl
        simp [ResultPorts.owners,t] at props
        exact (List.count_eq_zero.mp props.1) mem
      exact ⟨.inl neq,by simpa [ResultPorts.owners,t,Ne.symm neq,neq] using props⟩
  refine ⟨⟨valid,?_⟩,?_⟩
  · intro i mem
    obtain ⟨d,one,old,w⟩ := other i mem
    refine ⟨one,?_,w⟩
    simpa only [count,mark,env i d,vac i d] using old
  · rintro ⟨i,t⟩ mem
    cases own : t.resource
    · simp [CanPack,own,vars]
    · have d := (other i (List.mem_filterMap.mpr ⟨(i,t),mem,by simp [own]⟩)).1
      simp [CanPack,own,env i d,jobs]

private abbrev PackState := Frame × Array Stored

private theorem packFold
    {step : Nat × Ty → PackState → Check (ForInStep PackState)}
    {u : PackState} (ready : Offered ms u.1 fields)
    (each : ∀ x ty tail (z : PackState), Offered ms z.1 ((x,ty)::tail) →
      (Success (step (x,ty) z) ↔ CanPack z.1 s x ty) ∧
      ∀ t, step (x,ty) z = .ok t →
        ∃ m, t = .yield m ∧ More ms tail s z.1 m.1) :
    Success (forIn fields u step) ↔ ∀ z ∈ fields, CanPack u.1 s z.1 z.2 := by
  induction fields generalizing u with
  | nil => rw [List.forIn_nil]; exact iff_of_true ⟨_,rfl⟩ (by simp)
  | cons pair fields ih =>
    obtain ⟨x,ty⟩ := pair
    rw [List.forIn_cons,subsequent,List.forall_mem_cons]
    obtain ⟨one,cont⟩ := each x ty fields u ready
    constructor
    · rintro ⟨t,stepOK,rest⟩
      obtain ⟨m,rfl,next⟩ := cont t stepOK
      exact ⟨one.mp ⟨_,stepOK⟩,fun z mem => (next.same z mem).mpr ((ih next.out).mp rest z mem)⟩
    · rintro ⟨ok,tail⟩
      obtain ⟨t,stepOK⟩ := one.mpr ok
      obtain ⟨m,rfl,next⟩ := cont t stepOK
      exact ⟨_,stepOK,(ih next.out).mpr (fun z mem => (next.same z mem).mp (tail z mem))⟩

private theorem ok_bind {α β : Type} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

private theorem success_map {α β : Type} {x : Check α} {k : α → β} :
    Success (x >>= fun v => pure (k v)) ↔ Success x := by
  cases x
  · exact iff_of_false (by rintro ⟨_,h⟩; contradiction) (by rintro ⟨_,h⟩; contradiction)
  · exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩

private theorem retired {j} (valid : Access.Valid ms f) (w : canWrite ms x) (src : f.env x = some j)
    (env : g.env = put f.env x none) (data : g.heap.data = put f.heap.data j none)
    (epoch : ∀ i, i ≠ j → g.heap.epoch i = f.heap.epoch i) (bundle : g.bundle = f.bundle)
    (trees : ∀ i, i ≠ j → g.trees[i]? = f.trees[i]?) : Access.Valid ms g :=
  (valid.retire w src env data epoch bundle trees).valid

private theorem seal_success (old : Offered ms f fields) :
    Success (sealCell f box fields) ↔ CanSeal f box fields := by
  rw [sealCell,subsequent,CanSeal]
  apply exists_congr
  intro parent
  rw [slot old.valid]
  apply and_congr_right
  intro named
  split
  · rename_i duplicate
    exact iff_of_false (by rintro ⟨_,h⟩; contradiction) (fun h => h.1 (by simpa using duplicate))
  · rename_i fresh
    rw [success_map]
    have blank : parent ∉ f.trees := by simpa using fresh
    simp only [blank,not_false_eq_true,true_and]
    refine packFold (u := (f,#[])) old ?_
    rintro id k rest ⟨u,ps⟩ ready
    dsimp only at ready ⊢
    split
    · rename_i plain
      simp at plain
      split
      · rename_i v found
        refine ⟨iff_of_true ⟨_,rfl⟩ (by simp [CanPack,plain,found]),?_⟩
        intro t hit
        cases hit
        exact ⟨_,rfl,next_pack ready ready.valid (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl⟩
      · rename_i missing
        exact ⟨iff_of_false (by rintro ⟨_,h⟩; contradiction) (by
          cases found : u.vars[id]? <;> simp [CanPack,plain,found] at *),by intros; contradiction⟩
    rename_i own
    simp at own
    obtain ⟨_,one,write⟩ := ready.inputs id (by simp [ResultPorts.owners,own])
    split
    · rename_i empty
      simp at empty
      have absent : u.env id = none := (count_one one).elim (fun p => False.elim (p.2 empty)) (·.1)
      refine ⟨iff_of_true ⟨_,rfl⟩ (by simp [CanPack,own,absent]),?_⟩
      intro t hit
      cases hit
      refine ⟨_,rfl,next_pack ready (ready.valid.same (g := {u with vacant := u.vacant.erase id}) rfl rfl rfl rfl).valid
        (fun _ _ => rfl) ?_ rfl rfl⟩
      intro i d
      simp [own] at d
      simp [List.count_erase_of_ne d]
    rename_i live
    simp at live
    have active := (count_one one).elim (·.1)
      (fun h => False.elim (live (List.count_pos_iff.mp (by omega))))
    obtain ⟨j,slotX⟩ := Option.isSome_iff_exists.mp active
    obtain ⟨v,payload⟩ := Option.isSome_iff_exists.mp (ready.valid.live slotX)
    simp only [sealField,(slot ready.valid).mpr slotX,payload,ok_bind]
    split
    · rename_i cycle
      exact ⟨iff_of_false (by rintro ⟨_,h⟩; contradiction) (by
        simp [CanPack,own,slotX] at *
        grind),by intros; contradiction⟩
    split
    · rename_i busy
      exact ⟨iff_of_false (by rintro ⟨_,h⟩; contradiction) (by
        simp only [CanPack,own,ite_true]
        intro no
        rw [(no j slotX).2.2] at busy
        contradiction),by intros; contradiction⟩
    rename_i ne quiet
    simp at ne
    refine ⟨iff_of_true ⟨_,rfl⟩ ?_,?_⟩
    · simp only [CanPack,own,ite_true]
      intro y found
      rw [slotX] at found
      cases found
      exact ⟨ne.1,ne.2,Bool.eq_false_iff.mpr quiet⟩
    intro t hit
    cases hit
    refine ⟨_,rfl,next_pack ready ?_ ?_ (fun _ _ => rfl) rfl rfl⟩
    · refine retired ready.valid write slotX rfl rfl (fun i d => ?_) rfl (fun i d => ?_)
      · simp [put,d]
      · simp [Std.HashMap.getElem?_erase,Ne.symm d]
    · intro i d
      simp [own] at d
      simp [put,d]

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure} {pre : List Op}

theorem seal_ready (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.seal box fields]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    Success (sealCell f box fields) ↔ CanSeal f box fields := by
  obtain ⟨valid,req⟩ := entrance h next before trivial
  have writable := next.allOps (Access.allowed h.member) (.seal box fields) (by simp)
  simp [respects] at writable
  refine seal_success (ms := p.modes) ⟨valid,?_⟩
  intro i mem
  have one := req i mem
  exact ⟨one.1,one.2,writable.2 i mem⟩

def Occupied (f : Frame) (x : Nat) : Prop := (f.env x).isSome ∨ x ∈ f.vacant

def Added (used : Nat → Prop) (x : Nat) (ty : Ty) :=
  fun j => used j ∨ (j = x ∧ ty.resource)

def OwnedPart : Stored → Bool
  | .value _ => false
  | _ => true

def Layout : (Nat → Prop) → List (Nat × Ty) → List Stored → Prop
  | _,[],[] => True
  | used,(x,ty)::tail,part::parts =>
    ty.resource = OwnedPart part ∧ ¬used x ∧ Layout (Added used x ty) tail parts
  | _,_,_ => False

def CanOpen (f : Frame) (box : Nat) (fields : List (Nat × Ty)) :=
  ∃ s, f.env box = some s ∧ ∃ ps, f.trees[s]? = some ps ∧ fields.length = ps.size ∧
    Layout (Occupied f) fields ps.toList

private def Bound (f : Frame) := ∀ i, f.width ≤ i → f.heap.data i = none

private theorem consume_part {xs ys : Subarray Stored} {v : Stored}
    (pop : Std.Stream.next? xs = some (v,ys)) : xs.toList = v :: ys.toList := by
  simp only [Std.Stream.next?] at pop
  split at pop
  · rename_i lt
    cases pop
    have size : xs.start < (xs.array.toList.take xs.stop).length := by
      rw [List.length_take,Array.length_toList]
      have := xs.stop_le_array_size; omega
    rw [Subarray.toList_eq_drop_take,Subarray.toList_eq_drop_take,List.drop_eq_getElem_cons size,
      List.getElem_take,Array.getElem_toList]
    rfl
  · contradiction

private abbrev OpenState := Frame × Subarray Stored

private theorem openFold
    {step : Nat × Ty → OpenState → Check (ForInStep OpenState)}
    {u : OpenState} (bound : Bound u.1) (size : u.2.size = fields.length)
    (each : ∀ x ty (z : OpenState) part ys, Bound z.1 → Std.Stream.next? z.2 = some (part,ys) →
      (Success (step (x,ty) z) ↔ ty.resource = OwnedPart part ∧ ¬Occupied z.1 x) ∧
      ∀ t, step (x,ty) z = .ok t → ∃ m, t = .yield (m,ys) ∧
        Bound m ∧ Occupied m = Added (Occupied z.1) x ty) :
    Success (forIn fields u step) ↔ Layout (Occupied u.1) fields u.2.toList := by
  induction fields generalizing u with
  | nil =>
    have eq : u.2.toList = [] := by
      rw [Subarray.toList_eq_drop_take]
      apply List.drop_eq_nil_of_le
      rw [List.length_take]
      rw [Subarray.size_eq,List.length_nil] at size
      omega
    rw [eq,List.forIn_nil,Layout]
    exact iff_of_true ⟨_,rfl⟩ trivial
  | cons pair fields ih =>
    obtain ⟨x,ty⟩ := pair
    obtain ⟨part,ys,pop,smaller⟩ := next_part u.2 (n := fields.length) size
    rw [consume_part pop,Layout,List.forIn_cons,subsequent]
    obtain ⟨one,cont⟩ := each x ty u part ys bound pop
    constructor
    · rintro ⟨t,ok,rest⟩
      obtain ⟨m,rfl,within,eq⟩ := cont t ok
      have out := (ih (u := (m,ys)) within smaller).mp rest
      dsimp only at out
      rw [eq] at out
      obtain ⟨kind,blank⟩ := one.mp ⟨_,ok⟩
      exact ⟨kind,blank,out⟩
    · rintro ⟨kind,blank,tail⟩
      obtain ⟨t,ok⟩ := one.mpr ⟨kind,blank⟩
      obtain ⟨m,rfl,within,eq⟩ := cont t ok
      rw [← eq] at tail
      exact ⟨_,ok,(ih (u := (m,ys)) within smaller).mpr tail⟩

private theorem open_success (alive : Access.Valid ms f) (track : Bound f) :
    Success (openCell f box fields) ↔ CanOpen f box fields := by
  rw [openCell,subsequent,CanOpen]
  apply exists_congr
  intro parent
  rw [slot alive]
  apply and_congr_right
  intro named
  split
  · rename_i ps hit
    simp only [hit,Option.some.injEq,exists_eq_left']
    split
    · rename_i len
      simp at len
      simp only [len,true_and]
      rw [success_map]
      refine (openFold (u := ({f with trees := f.trees.erase parent},Std.toStream ps))
        track ?_ ?_).trans ?_
      · simp [Subarray.size_eq,Std.toStream,len]
      case refine_3 =>
        simp [Subarray.toList_eq_drop_take,Std.toStream]
        rw [List.take_of_length_le (by simp)]
        rfl
      rintro id k ⟨u,xs⟩ part ys width pop
      dsimp only at width pop ⊢
      rw [pop]
      dsimp only
      cases part <;> dsimp only
      all_goals
        split
        case isFalse =>
          rename_i wrong
          exact ⟨iff_of_false (by rintro ⟨_,q⟩; contradiction) (by simp [OwnedPart] at wrong ⊢; grind),
            by intros; contradiction⟩
        split
        case isTrue =>
          rename_i used
          exact ⟨iff_of_false (by rintro ⟨_,q⟩; contradiction)
            (fun z => z.2 (by simpa [Occupied] using used)),by intros; contradiction⟩
        rename_i kind blank
        simp at kind blank
      case value.isTrue.isFalse =>
        refine ⟨iff_of_true ⟨_,rfl⟩ (by simp [kind,OwnedPart,Occupied,blank]),?_⟩
        intro t step
        cases step
        refine ⟨_,rfl,width,?_⟩
        funext j; simp [Occupied,Added,kind]
      case vacant.isTrue.isFalse =>
        refine ⟨iff_of_true ⟨_,rfl⟩ (by simp [kind,OwnedPart,Occupied,blank]),?_⟩
        intro t step
        cases step
        refine ⟨_,rfl,width,?_⟩
        funext j; simp [Occupied,Added,kind]; grind
      case owned.isTrue.isFalse =>
        have free := (first_free u (width _ (Nat.le_refl _))).1
        simp only [Heap.step,free]
        refine ⟨iff_of_true ⟨_,rfl⟩ (by simp [kind,OwnedPart,Occupied,blank]),?_⟩
        intro t step
        cases step
        refine ⟨_,rfl,?_,?_⟩
        · intro i le
          dsimp only at le ⊢
          simp [put,show i ≠ freeSlot u by omega,width i (by omega)]
        · funext j
          by_cases same : j = id <;> simp [Occupied,Added,kind,put,same]
    · rename_i len
      exact iff_of_false (by rintro ⟨_,h⟩; contradiction) (fun h => len (beq_iff_eq.mpr h.1))
  · rename_i none
    exact iff_of_false (by rintro ⟨_,h⟩; contradiction) (by
      rintro ⟨_,hit,_⟩
      exact none _ hit)

theorem open_ready {ids} (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.openCell box fields ids]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    Success (openCell f box fields) ↔ CanOpen f box fields :=
  open_success (entrance h next before trivial).1 before.last.data

def block : ElementOp → Nat
  | .relocate x _ | .append x .. | .take x .. | .get x .. | .set x .. | .swapLast x .. => x

def layoutOffset : ElementOp → Nat
  | .relocate .. => 1
  | _ => 0

def ElementReady (f : Frame) (op : ElementOp) (l : CellLayout) : Prop :=
  ∃ raw : Int, f.stack[layoutOffset op]? = some (.scalar raw) ∧
    ∃ s, f.env (block op) = some s ∧
    let xs := f.trees[s]?.getD #[]
    let size := raw.toNat / 64
    raw.toNat < (2^70) ∧ l.alignment ≤ 2^(raw.toNat % 64) ∧ Buffer.fits size l.size xs.size ∧
    match op with
    | .relocate _ dst => ∃ t, f.env dst = some t ∧
        ∃ layout : Int, ∃ tail, f.stack = .scalar layout :: tail ∧ t ≠ s ∧ t ∉ f.trees ∧ layout.toNat < (2^70) ∧
        layout.toNat / 64 > size ∧ layout.toNat % 64 ≥ raw.toNat % 64
    | .append _ id ty => Buffer.fits size l.size (xs.size+1) ∧ CanPack f s id ty
    | .take _ id ty _ => ∃ v, xs.back? = some v ∧ loanPart l (some v) ∧
        ty.resource = OwnedPart v ∧ ¬Occupied f id
    | .swapLast _ index => ∃ i : Int, f.vars[index]? = some (.scalar i) ∧ 0 ≤ i ∧ i.toNat < xs.size ∧
        loanPart l xs[i.toNat]?
    | .set _ index id => ∃ i : Int, f.vars[index]? = some (.scalar i) ∧ 0 ≤ i ∧ i.toNat < xs.size ∧
        (∃ v, xs[i.toNat]? = some (.value v)) ∧ (f.vars[id]?).isSome
    | .get _ _ index => ∃ i : Int, f.vars[index]? = some (.scalar i) ∧ 0 ≤ i ∧ i.toNat < xs.size ∧
        ∃ v, xs[i.toNat]? = some (.value v)

private theorem append_ready {l} (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.elements (.append box x ty) l]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (found : f.env box = some s) :
    Success (sealCell {f with trees := f.trees.erase s} box [(x,ty)]) ↔ CanPack f s x ty := by
  obtain ⟨valid,req⟩ := entrance h next before trivial
  have writable := next.allOps (Access.allowed h.member) (.elements (.append box x ty) l) (by simp)
  have offered : Offered p.modes {f with trees := f.trees.erase s} [(x,ty)] := by
    refine ⟨⟨valid.live,valid.unique,valid.outputs⟩,?_⟩
    intro i mem
    cases own : ty.resource
    · simp [ResultPorts.owners,own] at mem
    · simp [ResultPorts.owners,own] at mem
      subst i
      have one := (req x (by simp [owners,own])).2
      simp [respects,own] at writable
      exact ⟨by simp [ResultPorts.owners,own],one,writable.2⟩
  rw [seal_success offered]
  simp [CanSeal,found]
  rfl

private theorem take_ready {v} (valid : Access.Valid ms f) (track : Bound f)
    (found : f.env box = some s) :
    Success (openCell {f with trees := f.trees.insert s #[v]} box [(x,ty)]) ↔
      ty.resource = OwnedPart v ∧ ¬Occupied f x := by
  rw [open_success (f := {f with trees := f.trees.insert s #[v]}) (ms := ms) ⟨valid.live,valid.unique,valid.outputs⟩ track]
  simp [CanOpen,found,Layout,Occupied]

theorem elements_ready {op l} (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.elements op l]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    Success (elements f op l) ↔ ElementReady f op l := by
  have valid := (entrance h next before trivial).1
  cases op <;> dsimp only [elements,ElementReady,block,layoutOffset]
  all_goals
    split
    case h_2 =>
      rename_i no
      exact iff_of_false (by rintro ⟨_,h⟩; contradiction)
        (by rintro ⟨raw,found,_⟩; exact no _ found)
    rename_i raw hit
    rw [subsequent]
    conv => rhs; simp only [hit,Option.some.injEq,Value.scalar.injEq,exists_eq_left']
    apply exists_congr
    intro s
    rw [slot valid]
    apply and_congr_right
    intro bound
    split
    case isFalse =>
      rename_i bad
      refine iff_of_false (by rintro ⟨_,h⟩; contradiction) ?_
      rintro ⟨a,b,c,_⟩
      exact bad (by simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨a,b⟩,c⟩)
    rename_i good
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    have cap : raw.toNat < 2^70 := good.1.1
    rw [and_iff_right cap,and_iff_right good.1.2,and_iff_right good.2]
  · split
    · rename_i fits
      rw [and_iff_right fits,subsequent,← append_ready h next before bound]
      refine ⟨?_,?_⟩
      · rintro ⟨r,ok,_⟩; exact ⟨r,ok⟩
      · rintro ⟨r,ok⟩
        obtain ⟨j,m,parts,src,_,_,out,columns,_⟩ := sealed ok
        have eq := (live_ok src).1
        dsimp only at eq
        rw [bound] at eq
        cases eq
        have len := columns.size
        cases parts with
        | mk ps =>
          cases ps with
          | nil => contradiction
          | cons v vs =>
            cases vs
            · exact ⟨r,ok,by rw [out]; exact ⟨_,rfl⟩⟩
            · contradiction
    · rename_i full
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (fun fail => full fail.1)
  · split
    · rename_i part back
      conv => rhs; simp only [back,Option.some.injEq,exists_eq_left']
      split
      · rename_i checked
        rw [success_map,and_iff_right checked]
        exact take_ready valid before.last.data bound
      · rename_i no
        exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (fun h => no h.1)
    · rename_i empty
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by rintro ⟨_,k,_⟩; exact empty _ k)
  · split
    case h_2 =>
      rename_i no
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by rintro ⟨_,k,_⟩; exact no _ k)
    rename_i index atIdx
    conv => rhs; simp only [atIdx,Option.some.injEq,Value.scalar.injEq,exists_eq_left']
    split
    · rename_i idx
      simp only [Bool.and_eq_true,decide_eq_true_eq] at idx
      rw [and_iff_right idx.1,and_iff_right idx.2]
      split
      · exact iff_of_true ⟨_,rfl⟩ ⟨_,by assumption⟩
      · rename_i no
        exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by rintro ⟨_,k⟩; exact no _ k)
    · rename_i bad
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction)
        (fun z => bad (by simp [z.1,z.2.1]))
  · split
    case h_2 =>
      rename_i no
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by rintro ⟨_,k,_⟩; exact no _ k)
    rename_i index atIdx
    conv => rhs; simp only [atIdx,Option.some.injEq,Value.scalar.injEq,exists_eq_left']
    split
    · rename_i idx
      rw [and_iff_right idx.1,and_iff_right idx.2,getElem?_pos (f.trees[s]?.getD #[]) index.toNat idx.2]
      split
      · rename_i v old
        split
        · rename_i value found
          exact iff_of_true ⟨_,rfl⟩ ⟨⟨v,by rw [old]⟩,by simp [found]⟩
        · rename_i no
          exact iff_of_false (by rintro ⟨_,err⟩; contradiction)
            (fun z => by obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp z.2; exact no _ hit)
      · rename_i no
        exact iff_of_false (by rintro ⟨_,err⟩; contradiction)
          (by rintro ⟨⟨_,k⟩,_⟩; exact no _ (Option.some.inj k))
    · rename_i bad
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (fun z => bad ⟨z.1,z.2.1⟩)
  · split
    case h_2 =>
      rename_i no
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by rintro ⟨_,k,_⟩; exact no _ k)
    rename_i index atIdx
    conv => rhs; simp only [atIdx,Option.some.injEq,Value.scalar.injEq,exists_eq_left']
    split
    · rename_i idx
      simp only [Bool.and_eq_true,decide_eq_true_eq] at idx
      rw [and_iff_right idx.1,and_iff_right idx.2]
      split
      · exact iff_of_true ⟨_,rfl⟩ (by assumption)
      · exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (by assumption)
    · rename_i bad
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction) (fun h => bad (by simp [h.1,h.2.1]))
  · rw [subsequent]
    apply exists_congr
    intro t
    rw [slot valid]
    apply and_congr_right
    intro dst
    split
    · rename_i lay tail head
      split
      · rename_i fit
        simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Std.HashMap.contains_eq_false_iff_not_mem,
          decide_eq_true_eq] at fit
        exact iff_of_true ⟨_,rfl⟩ ⟨lay,tail,head,fit.1.1.1.1,fit.1.1.1.2,fit.1.1.2,fit.1.2,fit.2⟩
      · rename_i bad
        refine iff_of_false (by rintro ⟨_,err⟩; contradiction) ?_
        rintro ⟨_,_,eq,a,b,c,d,e⟩
        rw [head] at eq
        cases eq
        apply bad
        simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Std.HashMap.contains_eq_false_iff_not_mem,
          decide_eq_true_eq]
        exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    · rename_i no
      exact iff_of_false (by rintro ⟨_,err⟩; contradiction)
        (by rintro ⟨_,_,k,_⟩; exact no _ _ k)

def Ready (f : Frame) : Op → Prop
  | .seal box fields => CanSeal f box fields
  | .openCell box fields _ => CanOpen f box fields
  | .elements op l => ElementReady f op l
  | _ => False

theorem ready_iff {op} (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (kind : Relevant op) : Success (step code.items d f op) ↔ Ready f op := by
  cases op <;> try contradiction
  all_goals simp only [step,executeOp,bind_pure,Ready]
  case «seal» => exact seal_ready h next before
  case openCell => exact open_ready h next before
  case elements => exact elements_ready h next before

/-- 已到达的聚合指令失败，当且仅当当前帧缺少所需动态条件。
    没有把指令成功、程序正常退出或完整 Matches 作为前提。 -/
theorem failure_iff {op} (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (kind : Relevant op) :
    (∃ e, step code.items d f op = .error e) ↔ ¬Ready f op := by
  rw [← ready_iff h next before kind]
  cases step code.items d f op <;> simp [Success]

end Accord.Run.AggregateSafety
