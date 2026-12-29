import SHITalgebra.Derived.Algebra.Inverse
import SHITalgebra.Derived.Algebra.BorrowContract

/-! 保留借用边界与权限，反转带槽的所有者变换。这里不反演堆中的值。 -/
namespace SHITalgebra.Owner.Borrow.Reversal
open Algebra Tagged

inductive Plan where
  | atom (i : Letter)
  | seq (p q : Plan)
  | borrow (m : Mode) (x y : Name) (body : Plan)

def forget : Plan → Code
  | .atom i => .atom (erase i)
  | .seq p q => .seq (forget p) (forget q)
  | .borrow m x y body => .borrow m x y (forget body)

-- 先由原权限检查器决定是否授权。只有读写需要从临时名解析到根名字。
def resolveName (l : Loans) : Letter → Letter
  | .read x => .read (l.root x)
  | .write x n => .write (l.root x) n
  | i => i

def reject : List Letter := [.move 0 0]
def guardWord (r y : Name) : List Letter := [.move r y,.move y r]

def encode (l : Loans) : Plan → List Letter
  | .atom i =>
    if (authorize l (erase i)).isSome then [resolveName l i] else reject
  | .seq p q => encode l p ++ encode l q
  | .borrow m x y body =>
    let r := l.root x
    if permitted l m x y then guardWord r y ++ encode (l.extend r y m) body
    else reject

theorem erase_encode (l : Loans) (p : Plan) :
    (encode l p).map erase = represent l (forget p) := by
  induction p generalizing l with
  | atom i =>
    cases i <;> simp only [encode,forget,erase,represent,authorize] <;>
      split <;> simp [resolveName,erase,reject]
  | seq p q ih jh => simp [encode,forget,represent,ih,jh]
  | borrow m x y b ih =>
    by_cases h : permitted l m x y = true <;>
      simp [encode,forget,represent,h,guardWord,erase,ih,reject]

variable {a b : State} {l : Loans} {x y r : Name} {p : Plan} {m : Mode}

-- 已被门控的名字在合法块内始终保留原绑定。包含任意深度的再借用。
theorem binding (h : Runs a (encode l p) b) (held : l.available r = false) :
    b.val r = a.val r := by
  obtain ⟨t,ok⟩ := a.property
  have raw := h.erase_record.1
  rw [erase_encode] at raw
  obtain ⟨u,pass⟩ := (Borrow.graph_iff l a b ok _).mp raw
  obtain ⟨⟨_,ops⟩,built,ran⟩ := Option.bind_eq_some_iff.mp pass
  have protectedName := protected_ops built held
  apply (frame_effect ran).1
  intro mem
  obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp mem
  have safe := protectedName i hi
  cases i <;> simp [touched,Protect] at hit safe <;> grind

theorem guard_iff : Runs a (guardWord r y) b ↔
    (a.val r).isSome ∧ a.val y = none ∧ a = b := by
  rw [← move_roundtrip,← denote_append]
  simp only [guardWord,Runs,tag,erase,true_and,exists_eq_right]
  rw [denote_append, Algebra.graph_mul]

theorem rejected : ¬ Runs a reject b := by
  intro h
  have raw := h.erase_record.1
  simp only [reject,List.map_cons,erase,List.map_nil,impossible] at raw
  exact raw

theorem block_iff : Runs a (encode l (.borrow m x y p)) b ↔
    (a.val (l.root x)).isSome ∧ a.val y = none ∧ permitted l m x y = true ∧
    Runs a (encode (l.extend (l.root x) y m) p) b := by
  by_cases pass : permitted l m x y = true
  · simp only [encode,pass,ite_true,Tagged.append,guard_iff,true_and]
    constructor
    · rintro ⟨_,⟨src,vac,rfl⟩,body⟩
      exact ⟨src,vac,body⟩
    · rintro ⟨src,vac,body⟩
      exact ⟨a,⟨src,vac,rfl⟩,body⟩
  · simp [encode,pass,rejected]

-- 不能在授权前用读替代写。只有通过授权之后，两者对所有权的作用才相同。
def undo : Letter → Letter
  | .write x n => .write x n
  | i => back i

def reversePlan : Plan → Plan
  | .atom i => .atom (undo i)
  | .seq p q => .seq (reversePlan q) (reversePlan p)
  | .borrow m x y body => .borrow m x y (reversePlan body)

private theorem undo_atom (l : Loans) (i : Letter) :
    Runs a (encode l (.atom i)) b ↔ Runs b (encode l (.atom (undo i))) a := by
  cases i with
  | write x n =>
    by_cases gate : (authorize l (.write x n)).isSome = true <;>
      simp only [encode,undo,erase,gate,ite_true]
    · exact back_iff a b (.write (l.root x) n) |>.trans (by
        simp [back,resolveName,Runs,tag,erase,write_eq_read])
    · simp [rejected]
  | move x y =>
    simp only [encode,undo,erase,back,authorize,Bool.and_comm (l.available y) (l.available x)]
    split
    · exact back_iff a b (.move x y)
    · simp [rejected]
  | create x s n | free x s | read x =>
    simp only [encode,undo,erase,back,authorize]
    split
    · exact back_iff a b _
    · simp [rejected]

theorem boundary_stable (h : Runs a (encode (l.extend r y m) p) b) :
    b.val r = a.val r ∧ b.val y = a.val y := by
  constructor
  · apply binding h
    cases m <;> simp [Loans.available,Loans.extend,put,Gate.openOwner]
  · exact binding h (by simp [Loans.available,Loans.extend,put])

theorem reverse_iff (l : Loans) (p : Plan) (a b : State) :
    Runs a (encode l p) b ↔ Runs b (encode l (reversePlan p)) a := by
  induction p generalizing a b l with
  | atom i => exact undo_atom l i
  | seq p q ih jh =>
    simp only [reversePlan,encode,Tagged.append]
    exact exists_congr fun c => by rw [ih l a c,jh l c b,and_comm]
  | borrow m x y body ih =>
    rw [reversePlan,block_iff,block_iff,← ih _ a b]
    constructor
    · rintro ⟨src,vac,gate,h⟩
      obtain ⟨rEq,yEq⟩ := boundary_stable h
      exact ⟨rEq.symm ▸ src,yEq.trans vac,gate,h⟩
    · rintro ⟨src,vac,gate,h⟩
      obtain ⟨rEq,yEq⟩ := boundary_stable h
      exact ⟨rEq ▸ src,yEq.symm.trans vac,gate,h⟩

theorem inverse (l : Loans) (p : Plan) :
    transform (encode l (reversePlan p)) = (transform (encode l p))⁻¹ :=
  Transform.ext fun a b => (reverse_iff l p b a).symm

private theorem lift_atom (i : Instr) (h : (denote (represent l (.atom i))).graph a b) :
    ∃ j : Letter, erase j = i ∧ Runs a (encode l (.atom j)) b := by
  cases gate : authorize l i with
  | none =>
    simp only [represent,gate,impossible] at h
    exact False.elim h
  | some k =>
    simp only [represent,gate] at h
    have build (j : Letter) (orig : erase j = i)
        (root : erase (resolveName l j) = k) (tagged : tag a.val k = some (resolveName l j)) :
        ∃ j : Letter, erase j = i ∧ Runs a (encode l (.atom j)) b := by
      refine ⟨j,orig,?_⟩
      simp [encode,orig,gate,Runs,root,tagged,h]
    cases i with
    | free x =>
      simp [authorize] at gate
      obtain ⟨_,rfl⟩ := gate
      have live := h
      change Observation.Path a.val [Instr.free x] b.val at live
      simp only [Observation.Path,exists_eq_right,Observation.Step] at live
      obtain ⟨s,bound⟩ := Option.isSome_iff_exists.mp live.1
      exact build (.free x s) rfl rfl (by simp [tag,bound,resolveName])
    | create x s n =>
      simp [authorize] at gate
      obtain ⟨_,rfl⟩ := gate
      exact build (.create x s n) rfl rfl rfl
    | move x y =>
      simp [authorize] at gate
      obtain ⟨_,rfl⟩ := gate
      exact build (.move x y) rfl rfl rfl
    | read x =>
      simp [authorize] at gate
      obtain ⟨_,rfl⟩ := gate
      exact build (.read x) rfl rfl rfl
    | write x n =>
      simp [authorize] at gate
      obtain ⟨_,rfl⟩ := gate
      exact build (.write x n) rfl rfl rfl

theorem lift_iff (l : Loans) (code : Code) (a b : State) :
    (denote (represent l code)).graph a b ↔
      ∃ p, forget p = code ∧ Runs a (encode l p) b := by
  constructor
  · induction code generalizing l a b with
    | atom i =>
      intro h
      obtain ⟨j,orig,run⟩ := lift_atom i h
      exact ⟨.atom j,by simp [forget,orig],run⟩
    | seq p q ih jh =>
      rw [represent,denote_append,Algebra.graph_mul]
      rintro ⟨c,h,k⟩
      obtain ⟨u,orig,first⟩ := (ih _ _ _) h
      obtain ⟨v,next,last⟩ := (jh _ _ _) k
      exact ⟨.seq u v,by simp [forget,orig,next],(Tagged.append ..).mpr ⟨c,first,last⟩⟩
    | borrow m x y body ih =>
      rw [block_action]
      split
      · rename_i gate
        rw [Algebra.graph_mul]
        rintro ⟨c,start,last⟩
        obtain ⟨src,vac,rfl⟩ := (move_roundtrip ..).mp start
        obtain ⟨u,orig,run⟩ := (ih _ _ _) last
        exact ⟨.borrow m x y u,by simp [forget,orig],block_iff.mpr ⟨src,vac,gate,run⟩⟩
      · exact fun h => False.elim h
  · rintro ⟨p,rfl,h⟩
    rw [← erase_encode]
    exact h.erase_record.1

-- 同一份许可环境下，真实检查器的每条成功路径都有通过检查的反向代表。
theorem checked_iff {t : Table} (ok : OwnOK a.val t) (l : Loans) (code : Code) :
    (∃ u, checked Table.step l code (a.val,t) = some (b.val,u)) ↔
    ∃ p, forget p = code ∧ Runs b (encode l (reversePlan p)) a := by
  change (∃ u, ((compile l a.val code).bind fun result =>
    evalWith Table.step a.val t result.2) = some (b.val,u)) ↔ _
  rw [← Borrow.graph_iff l a b ok code,lift_iff]
  exact exists_congr fun p => and_congr_right fun _ => reverse_iff l p a b

theorem reverse_checked {t u : Table} {code : Code} (ok : OwnOK a.val t)
    (pass : checked Table.step l code (a.val,t) = some (b.val,u)) :
    ∃ p, forget p = code ∧ Runs a (encode l p) b ∧
      ∃ v, checked Table.step l (forget (reversePlan p)) (b.val,u) = some (a.val,v) := by
  obtain ⟨p,orig,rev⟩ := (checked_iff (b := b) ok l code).mp ⟨u,pass⟩
  obtain ⟨⟨_,ops⟩,_,ran⟩ := Option.bind_eq_some_iff.mp pass
  have out := ok.after_eval (code := ops) ran
  refine ⟨p,orig,(reverse_iff ..).mpr rev,?_⟩
  apply (Borrow.graph_iff l b a out _).mp
  exact (lift_iff ..).mpr ⟨_,rfl,rev⟩

-- 换到内部权限环境后，入口测试可以和块体交换。并不允许对未授权的代码这样做。
theorem guard_commutes (l : Loans) (m : Mode) (r y : Name) (p : Plan) :
    let test := transform (guardWord r y)
    let body := transform (encode (l.extend r y m) p)
    test * body = body * test := by
  apply Transform.ext
  intro a b
  rw [Transform.graph_mul,Transform.graph_mul]
  constructor
  · rintro ⟨c,start,h⟩
    obtain ⟨src,vac,rfl⟩ := guard_iff.mp start
    obtain ⟨rootEq,aliasEq⟩ := boundary_stable h
    exact ⟨b,h,guard_iff.mpr ⟨rootEq.symm ▸ src,aliasEq.trans vac,rfl⟩⟩
  · rintro ⟨c,h,last⟩
    obtain ⟨src,vac,rfl⟩ := guard_iff.mp last
    obtain ⟨rootEq,aliasEq⟩ := boundary_stable h
    exact ⟨a,guard_iff.mpr ⟨rootEq ▸ src,aliasEq.symm.trans vac,rfl⟩,h⟩

end SHITalgebra.Owner.Borrow.Reversal
