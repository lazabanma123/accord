import SHITalgebra.Core.Storage.Sibling
import SHITalgebra.Core.Storage.Pinned

/-! 串行操作保留同一项资源事实。检查拒绝用 none 表示，业务错误属于状态。 -/
namespace SHITalgebra.Contract

variable {σ : Type}
abbrev Step (σ : Type) := σ → Option σ

def Preserves (op : Step σ) (held pre post : σ → Prop) : Prop :=
  ∀ s, pre s → held s → ∃ t, op s = some t ∧ post t ∧ held t

def seq (a b : Step σ) : Step σ := fun s => (a s).bind b

def run : List (Step σ) → Step σ
  | [] => some
  | f :: fs => seq f (run fs)

variable {H P M Q R : σ → Prop} {a b : Step σ} {fs : List (Step σ)}

-- 成功是前提的一部分。即使出口条件恒真，拒绝的入口也不满足 wp。
def wp (op : Step σ) (post : σ → Prop) (s : σ) : Prop :=
  ∃ t, op s = some t ∧ post t

theorem wp_mono (op : Step σ) (weaken : ∀ t, P t → Q t) (s : σ) :
    wp op P s → wp op Q s := by
  rintro ⟨t,pass,h⟩
  exact ⟨t,pass,weaken t h⟩

theorem wp_seq (a b : Step σ) (post : σ → Prop) :
    wp (seq a b) post = wp a (wp b post) := by
  funext s
  cases h : a s <;> simp [wp,seq,h]

theorem preserves_iff : Preserves a H P Q ↔
    ∀ s, P s → H s → wp a (fun t => Q t ∧ H t) s := Iff.rfl

-- 第二步的前提必须能从中间状态推出。
theorem compose (first : Preserves a H P M) (second : Preserves b H Q R)
    (bridge : ∀ s, M s → H s → Q s) : Preserves (seq a b) H P R := by
  rw [preserves_iff,wp_seq]
  intro s pre held
  exact wp_mono a (fun m h => second m (bridge m h.1 h.2) h.2) s
    (preserves_iff.mp first s pre held)

-- 每条边可以使用不同的前后条件。H 在整条链上固定。
inductive Chain (held : σ → Prop) : (σ → Prop) → List (Step σ) → (σ → Prop) → Prop
  | nil {p q} : (∀ s, p s → held s → q s) → Chain held p [] q
  | cons {p m q f rest} : Preserves f held p m → Chain held m rest q →
      Chain held p (f :: rest) q

theorem Chain.sound (h : Chain H P fs Q) : Preserves (run fs) H P Q := by
  induction h with
  | nil imp => exact fun s p kept => ⟨s,rfl,imp s p kept,kept⟩
  | cons step _ ih => exact compose step ih (fun _ mid _ => mid)

theorem Chain.cut {xs ys : List (Step σ)} (h : Chain H P (xs ++ ys) Q) :
    ∃ m, Chain H P xs m ∧ Chain H m ys Q := by
  induction xs generalizing P with
  | nil => exact ⟨P,.nil (fun _ p _ => p),h⟩
  | cons f rest ih =>
    cases h with
    | cons step tail =>
      obtain ⟨m,left,right⟩ := ih tail
      exact ⟨m,.cons step left,right⟩

theorem Chain.at_prefix {xs : List (Step σ)} (h : Chain H P fs Q) (part : xs <+: fs)
    {s : σ} (pre : P s) (held : H s) : ∃ t, run xs s = some t ∧ H t := by
  obtain ⟨ys,rfl⟩ := part
  obtain ⟨_,left,_⟩ := h.cut
  obtain ⟨t,ran,_,keep⟩ := left.sound s pre held
  exact ⟨t,ran,keep⟩

-- 对已检查的操作列表，执行证据提供每一步的可执行性。
def Enabled (op : Step σ) (inv : σ → Prop) (s : σ) := inv s ∧ (op s).isSome = true

theorem checked_chain (steps : ∀ f ∈ fs, Preserves f H (Enabled f P) P) :
    Chain H (Enabled (run fs) P) fs P := by
  induction fs with
  | nil => exact .nil (fun _ pre _ => pre.1)
  | cons f rest ih =>
    apply Chain.cons (m := Enabled (run rest) P) _ (ih (fun g mem =>
      steps g (List.mem_cons_of_mem _ mem)))
    rintro s ⟨ok,pass⟩ held
    obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp pass
    obtain ⟨m,one,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨t,eq,post,keep⟩ := steps f List.mem_cons_self s
      ⟨ok,Option.isSome_iff_exists.mpr ⟨m,one⟩⟩ held
    rw [one] at eq
    cases eq
    exact ⟨m,one,⟨post,Option.isSome_iff_exists.mpr ⟨_,tail⟩⟩,keep⟩


-- 入口能建立共同不变量时，整条链无需事先给出执行结果。
theorem invariant_chain (steps : ∀ f ∈ fs, Preserves f H P P) :
    Chain H P fs P := by
  induction fs with
  | nil => exact .nil (fun _ p _ => p)
  | cons f rest ih =>
    exact .cons (steps f List.mem_cons_self)
      (ih (fun g mem => steps g (List.mem_cons_of_mem _ mem)))

section ArenaBlock
variable {c : Arena.Config} {s : Slot} {block : Storage.Block}

def Holds (s : Slot) (block : Storage.Block) (a : Arena.State) : Prop :=
  a.store.table.live s = true ∧ a.store.block s = block ∧ block.valid a.store.memory

def allocate (c : Arena.Config) (x : Slot) (n size align : Nat) : Step Arena.State :=
  fun a => Arena.alloc c a x n size align

-- 前提直接用对齐、槽位和容量表示。
theorem alloc_preserves {x : Slot} {n size align : Nat} (positive : 0 < size) :
    Preserves (allocate c x n size align) (Holds s block)
      (fun a => Arena.OK c a ∧ 0 < align ∧ a.store.table.live x = false ∧
        Arena.offset c a align + size ≤ c.capacity) (Arena.OK c) := by
  rintro a ⟨ok,room⟩ ⟨live,rfl,_⟩
  obtain ⟨b,pass⟩ := Option.isSome_iff_exists.mp
    ((Arena.alloc_iff (n := n)).mpr room)
  have pin := Storage.Pinned.arena_alloc ok live positive pass
  obtain ⟨mid,ran,on,same,backed⟩ := Storage.Pinned.pinned_prefix ok.covers ok.valid pin
    (List.prefix_refl _)
  rw [(Storage.Pinned.replay pin).1] at ran
  cases ran
  exact ⟨b,pass,(Arena.alloc_sound ok pass).1,on,same,backed⟩

def reset (c : Arena.Config) : Step Arena.State := fun a => some (Arena.reset c a)

-- 给出一个确有借用的入口，排除前提为空时的真空成立。
theorem reset_breaks {a : Arena.State} (ok : Arena.OK c a) (held : Holds s block a) :
    ¬ Preserves (reset c) (Holds s block) (Arena.OK c) (Arena.OK c) := by
  intro preserves
  obtain ⟨_,pass,_,on,_⟩ := preserves a ok held
  cases pass
  rw [(Arena.reset_sound ok).2.2.2.2.1 s] at on
  contradiction

-- 即使下一次分配复用槽号和地址，原来的存储世代也无法复原。
theorem reset_reuse {a b : Arena.State} {x : Slot} {n size align : Nat}
    (ok : Arena.OK c a) (held : Holds s block a)
    (pass : Arena.alloc c (Arena.reset c a) x n size align = some b) :
    ¬ Holds s block b := by
  intro after
  obtain ⟨ready,_,_,epoch,_⟩ := Arena.reset_sound ok
  have old := (ok.inside s held.1).2.2
  have fresh := ((Arena.alloc_sound ready pass).1.inside s after.1).2.2
  rw [held.2.1] at old
  rw [after.2.1,old] at fresh
  have same : b.generation = (Arena.reset c a).generation := by
    unfold Arena.alloc at pass
    dsimp only at pass
    split at pass <;> cases pass
    rfl
  omega

end ArenaBlock


section VecLoan
open Owner

abbrev State := Resize.Tag × Resize.Vec

-- OOM 已经返回。后缀不再检查请求，也不再改变状态。
def grow (cfg : Provider.Config) (base : Nat) (r : Provider.Request) : Step State
  | (.ok,v) => Resize.resize cfg base v r
  | (.outOfMemory,v) => some (.outOfMemory,v)

variable {cfg : Provider.Config} {base : Nat} {rs : List Provider.Request}
  {a : Sibling.View} {l : Sibling.Loan} {v : Resize.Vec}

def Valid (cfg : Provider.Config) (base : Nat) (st : State) := Resize.OK cfg base st.2
def Borrowed (base : Nat) (a : Sibling.View) (l : Sibling.Loan) (st : State) :=
  Sibling.Held base st.2 a l

theorem grow_preserves {r : Provider.Request} :
    Preserves (grow cfg base r) (Borrowed base a l)
      (Enabled (grow cfg base r) (Valid cfg base)) (Valid cfg base) := by
  rintro ⟨tag,w⟩ ⟨ok,pass⟩ held
  cases tag with
  | outOfMemory => exact ⟨_,rfl,ok,held⟩
  | ok =>
    change Resize.OK cfg base w at ok
    cases valid : Resize.validate base w r with
    | none => simp [grow,Resize.resize,valid] at pass
    | some p =>
      obtain ⟨t,u,step,good,result⟩ := Resize.sound ok valid
      refine ⟨(t,u),step,good,?_⟩
      cases t with
      | outOfMemory =>
        have same : u = w := result.2
        subst u
        exact held
      | ok => exact Sibling.kept held (Sibling.committed ok valid result.2)

def requests (cfg : Provider.Config) (base : Nat) (rs : List Provider.Request) :=
  rs.map (grow cfg base)

theorem stopped : run (requests cfg base rs) (.outOfMemory,v) = some (.outOfMemory,v) := by
  induction rs with
  | nil => rfl
  | cons r rest ih => exact ih

theorem rounds_eq :
    run (requests cfg base rs) (.ok,v) = Resize.rounds cfg base v rs := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rest ih =>
    change (Resize.resize cfg base v r).bind (run (requests cfg base rest)) = _
    cases step : Resize.resize cfg base v r with
    | none => simp [Resize.rounds,step]
    | some pair =>
      obtain ⟨tag,u⟩ := pair
      cases tag <;> simp [Resize.rounds,step,ih,stopped]

theorem grow_chain :
    Chain (Borrowed base a l) (Enabled (run (requests cfg base rs)) (Valid cfg base))
      (requests cfg base rs) (Valid cfg base) := by
  apply checked_chain
  intro f mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact grow_preserves

-- 将通用前缀结论送回原来的扩容语义。所有前缀使用同一份入口借用。
theorem read_prefix {part : List Provider.Request} {out : State}
    (ok : Resize.OK cfg base v) (loan : Sibling.borrow base v a = some l)
    (ran : Resize.rounds cfg base v rs = some out) (pre : part <+: rs) :
    ∃ tag u, Resize.rounds cfg base v part = some (tag,u) ∧
      Sibling.Held base u a l ∧
      (u.frame.pool l.buffer.provider).store.memory (l.address a) = some l.buffer.block.backing ∧
      u.frame.stack.state.env a.cell = some l.element ∧
      u.frame.stack.state.table.live l.element = true := by
  have enabled : Enabled (run (requests cfg base rs)) (Valid cfg base) (.ok,v) :=
    ⟨ok,Option.isSome_iff_exists.mpr ⟨out,rounds_eq.trans ran⟩⟩
  obtain ⟨⟨tag,u⟩,pass,held⟩ := (grow_chain (a := a) (l := l)).at_prefix
    (pre.map (grow cfg base)) enabled (Sibling.entered ok loan)
  have result := rounds_eq.symm.trans pass
  exact ⟨tag,u,result,held,Sibling.backed (Resize.rounds_sound ok result).1 held⟩

end VecLoan

end SHITalgebra.Contract
