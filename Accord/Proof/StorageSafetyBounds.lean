import Accord.Proof.AccessState
import Accord.Proof.SlotPath

/-! 解释器对值栈中的描述符、字节和定长数组的实际检查。
    堆上的读取与写入由相邻的 mem 指令负责。在这里只追踪这些操作数和结果。 -/
namespace Accord.Run.StorageSafety
open Physical

variable {f g : Frame}

theorem pop_stack {v} (ok : pop f = .ok (v,g)) : f.stack = v :: g.stack := by
  unfold pop at ok
  split at ok
  · rename_i _ _ eq
    cases ok
    exact eq
  contradiction

theorem int_stack {v} (ok : popInt f = .ok (v,g)) : f.stack = .scalar v :: g.stack := by
  unfold popInt at ok
  obtain ⟨⟨z,_⟩,first,rest⟩ := bind_ok ok
  cases z <;> first | contradiction | cases rest; exact pop_stack first

def ByteRead (f g : Frame) : Prop :=
  ∃ i layout tail, f.stack = .scalar i :: .scalar layout :: tail ∧
    layout.toNat < 2^70 ∧ 0 ≤ i ∧ i < layout / 64 ∧ g.stack = .scalar 0 :: tail

theorem byte (ok : storageOp f .byte = .ok g) : ByteRead f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨layout,t⟩,two,out⟩ := bind_ok rest
  dsimp only at out
  split at out
  · contradiction
  split at out
  · rename_i full valid
    cases out
    refine ⟨_,_,_,(pop_stack one).trans (congrArg _ (int_stack two)),Nat.lt_of_not_ge full,?_⟩
    simp at valid
    exact ⟨valid.1,valid.2,rfl⟩
  contradiction

def Initialization (f g : Frame) (size alignment : Nat) : Prop :=
  ∃ v layout tail, f.stack = .scalar v :: .scalar layout :: tail ∧
    layout.toNat < 2^70 ∧ layout / 64 ≥ size ∧ 2 ^ (layout.toNat % 64) ≥ alignment ∧
    g.stack = .scalar v :: tail

theorem initialize_block {id size alignment}
    (ok : storageOp f (.initialize id size alignment) = .ok g) :
    Initialization f g size alignment := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨layout,t⟩,two,out⟩ := bind_ok rest
  dsimp only at out
  split at out
  · contradiction
  split at out
  · rename_i full valid
    cases out
    refine ⟨_,_,_,(pop_stack one).trans (congrArg _ (int_stack two)),Nat.lt_of_not_ge full,?_⟩
    simp at valid
    exact ⟨valid.1,valid.2,rfl⟩
  contradiction

def Repeated (f g : Frame) (n : Nat) : Prop :=
  ∃ v tail, f.stack = .scalar v :: tail ∧ g.stack = .fixedArray n v {} :: tail

theorem array_repeat {n width} (ok : storageOp f (.arrayRepeat n width) = .ok g) :
    Repeated f g n := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  cases rest
  exact ⟨_,_,pop_stack one,rfl⟩

def ArrayRead (f g : Frame) : Prop :=
  ∃ i n v edits tail, f.stack = .scalar i :: .fixedArray n v edits :: tail ∧
    0 ≤ i ∧ i.toNat < n ∧ g.stack = .scalar (edits[i.toNat]?.getD v) :: tail

theorem array_get {signed} (ok : storageOp f (.arrayGet signed) = .ok g) :
    ArrayRead f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨z,t⟩,two,out⟩ := bind_ok rest
  cases z <;> try contradiction
  dsimp only at out
  split at out
  · rename_i valid
    cases out
    simp at valid
    exact ⟨_,_,_,_,_,(pop_stack one).trans (congrArg _ (pop_stack two)),valid.1,valid.2,rfl⟩
  contradiction

def ArrayWrite (f g : Frame) : Prop :=
  ∃ value i n v edits tail,
    f.stack = .scalar value :: .scalar i :: .fixedArray n v edits :: tail ∧
    0 ≤ i ∧ i.toNat < n ∧
    g.stack = .fixedArray n v
      (if value == v then edits.erase i.toNat else edits.insert i.toNat value) :: tail

theorem array_set (ok : storageOp f .arraySet = .ok g) : ArrayWrite f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨i,t⟩,two,update⟩ := bind_ok rest
  obtain ⟨⟨z,u⟩,three,out⟩ := bind_ok update
  cases z <;> try contradiction
  dsimp only at out
  split at out
  · rename_i valid
    cases out
    simp at valid
    have args := (int_stack two).trans (congrArg _ (pop_stack three))
    exact ⟨_,_,_,_,_,_,(pop_stack one).trans (congrArg _ args),valid.1,valid.2,rfl⟩
  contradiction

/-- 失败分支留下旧描述符。只有成功分支返回非空、对齐、未越界的新区间。
    请求与后备描述符均由解释器按 toNat 解码，不对任意输入预设编码合法。 -/
def Reservation (f g : Frame) : Prop :=
  ∃ backing request tail,
    f.stack = .scalar backing :: .scalar request :: tail ∧
    let layout := backing.toNat % 2^70
    let align := 2 ^ (request.toNat % 64)
    (g.stack = .scalar backing.toNat :: .scalar 0 :: .scalar request :: tail) ∨
      ∃ first last : Nat,
        align ≤ 2 ^ (layout % 64) ∧ f.exec.remaining ≠ some 0 ∧
        backing.toNat / 2^70 ≤ first ∧ first % align = 0 ∧ first < last ∧
        last = first + request.toNat / 64 ∧ last ≤ layout / 64 ∧
        ∃ next : Nat, g.stack = .scalar next :: .scalar 1 :: .scalar request :: tail ∧
          next % 2^70 = layout ∧ next / 2^70 = last

theorem reserve (ok : storageOp f .reserve = .ok g) : Reservation f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  rename_i backing
  obtain ⟨⟨req,t⟩,two,out⟩ := bind_ok rest
  refine ⟨_,_,_,(pop_stack one).trans (congrArg _ (int_stack two)),?_⟩
  rw [popInt_shape two,pop_shape one] at out
  dsimp only at out ⊢
  split at out
  · rename_i first last range
    rw [range] at out
    cases out
    split at range
    · rename_i available
      simp at available
      obtain ⟨lo,aligned,lt,eq,hi⟩ := slice_bounds range
      have pos : 0 < (2 : Nat)^70 := by decide
      refine .inr ⟨first,last,available.1,available.2,lo,aligned,lt,eq,hi,
        backing.toNat % 2^70 + last * 2^70,rfl,?_,?_⟩
      · rw [Nat.add_mul_mod_self_right,Nat.mod_mod]
      · rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),
          Nat.zero_add]
    contradiction
  · rename_i failed
    rw [failed] at out
    cases out
    exact .inl rfl

def ValidLayout (size alignment : Int) : Prop :=
  0 < size ∧ 0 < alignment ∧ alignment.toNat.log2 < 64 ∧
    alignment.toNat = 2 ^ alignment.toNat.log2

def Requested (f g : Frame) : Prop :=
  ∃ alignment size tail,
    f.stack = .scalar alignment :: .scalar size :: tail ∧
    ValidLayout size alignment ∧
    g.stack = .scalar (size * 64 + alignment.toNat.log2) :: tail

theorem request (ok : storageOp f .request = .ok g) : Requested f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨size,t⟩,two,out⟩ := bind_ok rest
  dsimp only at out
  repeat' first | contradiction | split at out
  rename_i valid
  cases out
  refine ⟨_,_,_,(pop_stack one).trans (congrArg _ (int_stack two)),?_,rfl⟩
  simpa [ValidLayout,and_assoc] using valid

def LayoutCheck (f g : Frame) : Prop :=
  ∃ alignment size tail result,
    f.stack = .scalar alignment :: .scalar size :: tail ∧
    g.stack = .scalar result :: tail ∧
    ((result = 1 ∧ ValidLayout size alignment) ∨ (result = 0 ∧ ¬ ValidLayout size alignment))

theorem valid_layout (ok : storageOp f .valid = .ok g) : LayoutCheck f g := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨⟨size,t⟩,two,out⟩ := bind_ok rest
  dsimp only at out
  split at out
  · cases out
    refine ⟨_,_,_,_,(pop_stack one).trans (congrArg _ (int_stack two)),rfl,?_⟩
    split
    · rename_i valid; left; exact ⟨rfl,by simpa [ValidLayout,and_assoc] using valid⟩
    · rename_i invalid; right; exact ⟨rfl,by simpa [ValidLayout,and_assoc] using invalid⟩
  contradiction

def Descriptor (f g : Frame) (measure : Int → Int) : Prop :=
  ∃ layout tail, f.stack = .scalar layout :: tail ∧ g.stack = .scalar (measure layout) :: tail

theorem size (ok : storageOp f .size = .ok g) :
    Descriptor f g (fun v => (v.toNat % 2^70 / 64 : Nat)) := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  cases rest
  exact ⟨_,_,pop_stack one,rfl⟩

theorem alignment (ok : storageOp f .alignment = .ok g) :
    Descriptor f g (fun v => 2 ^ (v.toNat % 64)) := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  cases rest
  exact ⟨_,_,pop_stack one,rfl⟩

def Packed (f g : Frame) (fields : List (Nat × Bool)) : Prop :=
  ∃ xs tail bits, f.stack = .record xs :: tail ∧ xs.size = fields.length ∧
    g.stack = .scalar bits :: tail

theorem pack {fields} (ok : storageOp f (.packValue fields) = .ok g) :
    Packed f g fields := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  dsimp only at rest
  split at rest
  · rename_i len
    obtain ⟨_,_,out⟩ := bind_ok rest
    cases out
    exact ⟨_,_,_,pop_stack one,eq_of_beq len,rfl⟩
  contradiction

def Unpacked (f g : Frame) (fields : List (Nat × Bool)) : Prop :=
  ∃ bits tail items, f.stack = .scalar bits :: tail ∧ g.stack = .record items :: tail ∧
    items.size = fields.length

private theorem unpack_count {fields : List (Nat × Bool)} {a b : Int × List Value}
    {step : Nat × Bool → Int × List Value → Check (ForInStep (Int × List Value))}
    (ok : forIn fields a step = .ok b)
    (inc : ∀ x t, ∃ u, step x t = .ok (.yield u) ∧ u.2.length = t.2.length + 1) :
    b.2.length = a.2.length + fields.length := by
  induction fields generalizing a with
  | nil => rw [List.forIn_nil] at ok; cases ok; simp
  | cons x xs ih =>
    obtain ⟨u,h,len⟩ := inc x a
    rw [List.forIn_cons,h] at ok
    have next := ih (a := u) ok
    simp only [List.length_cons]
    omega

theorem unpack {fields} (ok : storageOp f (.unpackValue fields) = .ok g) :
    Unpacked f g fields := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  cases v <;> try contradiction
  obtain ⟨_,loop,out⟩ := bind_ok rest
  cases out
  refine ⟨_,_,_,pop_stack one,rfl,?_⟩
  have count := unpack_count loop (by intro x t; exact ⟨_,rfl,rfl⟩)
  simpa using count

def Dependency (f g : Frame) (x p : Nat) : Prop :=
  ∃ s t, f.env x = some s ∧ f.env p = some t ∧
    (f.heap.data s).isSome ∧ (f.heap.data t).isSome ∧
    g.stack = f.stack ∧
    g.exec.events = f.exec.events.map (·.push s!"Depend slot={s} parent={t}")

theorem child {x p ms} (h : Access.Valid ms f) (ok : storageOp f (.child x p) = .ok g) :
    Dependency f g x p := by
  simp only [storageOp] at ok
  repeat' first | contradiction | split at ok
  rename_i hs _ _ ht
  cases ok
  exact ⟨_,_,hs,ht,h.live hs,h.live ht,rfl,rfl⟩

inductive ObservedSlot : SlotResult → Stored → Value → Prop where
  | payload : ObservedSlot .payload (.owned n fields) (.scalar (decode n))
  | absent : ObservedSlot .absent .vacant (.scalar 0)
  | field : ObservedSlot .field (.value v) v
  | item : ObservedSlot (.item layout) (.value v) v

def Inspection (f g : Frame) (b : Nat) (path : SlotPath) (kind : SlotResult) : Prop :=
  ∃ slot xs part raw v tail, f.env b = some slot ∧ (f.heap.data slot).isSome ∧
    f.trees[slot]? = some xs ∧ Reaches f xs path part ∧ ObservedSlot kind part v ∧
    f.stack = .scalar raw :: tail ∧ g.stack = v :: tail ∧
    g.trees = f.trees ∧ g.heap = f.heap ∧ g.env = f.env ∧ g.exec.remaining = f.exec.remaining

theorem inspection {b path kind ms} (h : Access.Valid ms f)
    (ok : storageOp f (.inspect b path kind) = .ok g) : Inspection f g b path kind := by
  simp only [storageOp] at ok
  obtain ⟨⟨v,r⟩,one,rest⟩ := bind_ok ok
  have stack := pop_stack one
  rw [pop_shape one] at rest
  cases v <;> try contradiction
  dsimp only at rest
  split at rest
  · rename_i slot live
    split at rest
    · rename_i xs trees
      split at rest <;> try contradiction
      all_goals
        rename_i hit
        cases rest
        exact ⟨slot,xs,_,_,_,_,live,h.live live,trees,inspect_reaches hit,by constructor,
          stack,rfl,rfl,rfl,rfl,rfl⟩
    contradiction
  contradiction

def Bounds (f g : Frame) : StorageOp → Prop
  | .inspect b path kind => Inspection f g b path kind
  | .arrayRepeat n _ => Repeated f g n
  | .arrayGet _ => ArrayRead f g
  | .arraySet => ArrayWrite f g
  | .reserve => Reservation f g
  | .child x p => Dependency f g x p
  | .valid => LayoutCheck f g
  | .request => Requested f g
  | .size => Descriptor f g (fun v => (v.toNat % 2^70 / 64 : Nat))
  | .alignment => Descriptor f g (fun v => 2 ^ (v.toNat % 64))
  | .byte => ByteRead f g
  | .initialize _ size alignment => Initialization f g size alignment
  | .packValue fields => Packed f g fields
  | .unpackValue fields => Unpacked f g fields

theorem bounds {ms op} (h : Access.Valid ms f) (ok : storageOp f op = .ok g) : Bounds f g op := by
  cases op with
  | arrayRepeat => exact array_repeat ok
  | inspect => exact inspection h ok
  | arrayGet => exact array_get ok
  | arraySet => exact array_set ok
  | reserve => exact reserve ok
  | child => exact child h ok
  | valid => exact valid_layout ok
  | request => exact request ok
  | size => exact size ok
  | alignment => exact alignment ok
  | byte => exact byte ok
  | «initialize» => exact initialize_block ok
  | packValue => exact pack ok
  | unpackValue => exact unpack ok

end Accord.Run.StorageSafety
