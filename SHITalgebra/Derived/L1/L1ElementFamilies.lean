import SHITalgebra.Derived.L1.L1Metadata
import SHITalgebra.Derived.L1.L1UnifiedInputs

/-! 动态元素清理契约。按源码中的容器位置收集可能请求的能力，
    与具体回放时真正执行的请求次数分开。 -/
namespace SHITalgebra.L1.Metadata
open Owner
open E.Capability (Key)
open Unified (Body)

def sites : Body → List (Name × Nat)
  | .leave _ => []
  | .container l _ _ b => (l.box,l.base) :: sites b
  | .takeLast l _ _ a b => (l.box,l.base) :: (sites a ++ sites b)
  | .step _ b | .direct _ b | .recursive _ b | .changeArgs _ b | .channel _ b
  | .parReturn _ b | .parallel _ b | .view _ b | .lexical _ b => sites b
  | .branch _ a b | .scope a b | .loop _ a b => sites a ++ sites b
  | .call _ a b c => sites a ++ sites b ++ sites c

def requirements (fs : List Family) (b : Body) : Option (List Key) := do
  let infos ← (sites b).eraseDups.mapM fun (x,s) => resolve fs x s
  return (infos.filterMap Info.release).eraseDups

def authorized (host : List Key) (fs : List Family) (b : Body) : Bool :=
  (requirements fs b).any (fun ks => ks.all (host.contains ·))

theorem sites_erased (b : Body) : sites b.eraseInputs = sites b := by
  induction b <;> simp_all [Body.eraseInputs,sites]

theorem requirements_static (fs : List Family) (b : Body) :
    requirements fs b.eraseInputs = requirements fs b := by
  simp only [requirements,sites_erased]

theorem authorized_static (host : List Key) (fs : List Family) (b : Body) :
    authorized host fs b.eraseInputs = authorized host fs b := by
  rw [authorized,requirements_static]; rfl

-- 即使创建名或具体槽与普通声明相同，两者也按各自来源解析。
theorem element_lookup (ds : List Decl) (fs : List Family) (box : Name) (base : Nat)
    (x : Name) (s : Slot) :
    (Policy.families ds fs).elementInfo box base x s = resolve fs box base := rfl

theorem ordinary_lookup (ds : List Decl) (fs : List Family) (x : Name) (s : Slot) :
    (Policy.families ds fs).lookup x s = (Policy.declared ds).lookup x s := rfl

variable {fs : List Family} {host : List Key} {b : Body} {box : Name} {base : Nat}

private theorem collected {ss : List (Name × Nat)} {infos : List Info}
    (ok : ss.mapM (fun (x,s) => resolve fs x s) = some infos) (hit : (box,base) ∈ ss) :
    ∃ i ∈ infos, resolve fs box base = some i := by
  induction ss generalizing infos with
  | nil => contradiction
  | cons a tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨i,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨is,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    obtain ⟨j,mem,h⟩ := ih more m
    exact ⟨j,List.mem_cons_of_mem _ mem,h⟩

-- 同一份有限授权适用于该位置生成的任意创建名、槽号和初值。
theorem authorized_site (ok : authorized host fs b = true) (hit : (box,base) ∈ sites b)
    (ds : List Decl) :
    ∃ i, resolve fs box base = some i ∧ (∀ k, i.release = some k → k ∈ host) ∧
      ∀ x s, (Policy.families ds fs).elementInfo box base x s = some i := by
  obtain ⟨_,req,all⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨infos,got,eq⟩ := Option.bind_eq_some_iff.mp req
  cases eq
  obtain ⟨i,mem,one⟩ := collected got (List.mem_eraseDups.mpr hit)
  refine ⟨i,one,?_,fun x s => (element_lookup ..).trans one⟩
  intro k hk
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all k
    (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_,mem,hk⟩)))

theorem register_element (ok : authorized host fs b = true) (hit : (box,base) ∈ sites b)
    (ds : List Decl) :
    ∃ i, (∀ k, i.release = some k → k ∈ host) ∧
      ∀ (w : World) x s v, (find w x).isNone → w.any (fun a => a.slot == s) = false →
        (elementAction box base (.create x s v)).run (.families ds fs) w =
          some (⟨x,s,i,none⟩ :: w,none) := by
  obtain ⟨i,found,grant,all⟩ := authorized_site ok hit ds
  have layout : i.layout = none := by
    unfold resolve at found
    split at found <;> cases found
    rfl
  refine ⟨i,grant,?_⟩
  intro w x s v name slot
  simp [elementAction,Action.run,register,all,name,slot,layout,guard]

open Creation (Event)
open RecUse (Cursor dropName)

private theorem minus_one {x : Name} {xs : List Name} (nd : xs.Nodup) (m : x ∈ xs) :
    (dropName xs x).length + 1 = xs.length := by
  unfold dropName
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨absent,once⟩ := List.nodup_cons.mp nd
    by_cases eq : a = x
    · subst a
      have h : tail.filter (· != x) = tail := List.filter_eq_self.mpr fun z hz => by
        have ne : z ≠ x := by rintro rfl; contradiction
        simp [ne]
      simp [h]
    · have rest := ih once ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
      simp [eq,rest]

def creates : Instr → Bool | .create .. => true | _ => false
def frees : Instr → Bool | .free .. => true | _ => false

private theorem grow_count (l : RecGrow.Layout) (d : Nat) (vs : List Nat) :
    ((RecGrow.events l d vs).map Event.instr).countP creates = vs.length := by
  induction vs generalizing d with
  | nil => rfl
  | cons h vs ih => simp only [RecGrow.events,List.map_cons,List.countP_cons,Event.instr,
      creates,ih,List.length_cons]; simp

private theorem balance {l : RecGrow.Layout} {st : Creation.State} {c : Cursor} {body : RecUse.Body}
    (ok : RecUse.valid l st c.held body = true) (nd : c.held.Nodup) :
    let r := RecUse.lower l c body
    (r.body.map Event.instr).countP creates + (c.held.length + c.depth) =
      r.last.held.length + r.last.depth := by
  induction body generalizing c with
  | done => simp [RecUse.lower,Event.instr,creates]
  | push v k ih =>
    have h := ih (c := c.more) ok nd
    simp only [RecUse.lower,RecUse.Path.prepend,List.cons_append,List.nil_append,
      List.map_cons,List.countP_cons,Event.instr,creates]
    simp only [Cursor.more] at *
    simp only [ite_true,Bool.false_eq_true,ite_false]
    omega
  | read x k ih =>
    simpa [RecUse.lower,RecUse.Path.prepend,Event.instr,creates] using
      ih (c := c) (Bool.and_eq_true_iff.mp ok).2 nd
  | putBack x k ih =>
    obtain ⟨mem,pass⟩ := Bool.and_eq_true_iff.mp ok
    have h := ih (c := c.back x) pass (nd.filter _)
    have size := minus_one nd (List.contains_iff_mem.mp mem)
    simp only [RecUse.lower,RecUse.Path.prepend,List.cons_append,List.nil_append,
      List.map_cons,List.countP_cons,Event.instr,creates,Cursor.back,Bool.false_eq_true,ite_false] at *
    omega
  | pop x yes no ih jh =>
    simp [RecUse.valid] at ok
    rw [RecUse.lower]
    split
    · exact jh ok.2 nd
    · have h := ih (c := c.take x) ok.1.2 (List.nodup_cons.mpr ⟨ok.1.1.2,nd⟩)
      simp only [RecUse.Path.prepend,List.cons_append,List.nil_append,List.map_cons,
        List.countP_cons,Event.instr,creates,Cursor.take,List.length_cons,Bool.false_eq_true,ite_false] at *
      omega

private theorem no_free (es : List Event) : (es.map Event.instr).countP frees = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Event.instr,frees,ih]

private theorem cleanup_count (xs : List Name) :
    (xs.map Instr.free).countP creates = 0 ∧ (xs.map Instr.free).countP frees = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [List.countP_cons,creates,frees,ih]

private theorem pre_count (l : RecGrow.Layout) (vs : List Nat) :
    ((RecGrow.pre l vs).map Event.instr).countP creates = vs.length := by
  rw [RecGrow.pre,List.map_append,List.countP_append,grow_count]
  rfl

-- 任意输入与合法的 push / pop / putBack 组合。被暂时拿在手中的元素也要清理。
theorem session_balance {l : RecGrow.Layout} {st : Creation.State} {body : RecUse.Body}
    (pass : RecUse.valid l st [] body = true) (vs : List Nat) :
    let ops := RecUse.code l vs body
    ops.countP creates = ops.countP frees := by
  have h := balance (c := Cursor.start l vs.length) pass (by simp [Cursor.start])
  change ((RecUse.path l vs body).body.map Event.instr).countP creates +
    (0 + vs.length) = _ at h
  simp only [RecUse.code,List.countP_append,(cleanup_count _).1,(cleanup_count _).2,no_free]
  rw [RecUse.events,List.map_append,List.countP_append,pre_count]
  simp only [RecUse.locals,List.length_append,Dynamic.names,List.length_map,List.length_range,
    Nat.zero_add,Nat.add_zero,RecUse.path] at *
  exact (Nat.add_comm ..).trans h

-- 取末元成功时仅交出一个元素，空分支无交接。前缀的长度没有上限。
theorem take_balance (u : TakeLast.Program) (input : TakeLast.Input) :
    let ops := TakeLast.code u input
    ops.countP creates = ops.countP frees + (match input with | .empty => 0 | .last .. => 1) := by
  cases input with
  | empty => rfl
  | last vs v =>
    simp only [TakeLast.code,RecGrow.release,List.countP_append,(cleanup_count _).1,
      (cleanup_count _).2,no_free,List.map_append,pre_count]
    simp [TakeLast.extra,Event.instr,creates,Dynamic.names,List.countP_cons]

end SHITalgebra.L1.Metadata
