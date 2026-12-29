import SHITalgebra.Derived.L1.L1Unified

/-! 在已生成的整槽清理点补入契约请求。每个候选保存一张完整的活实例表，
    不把不同分支的区间、来源和释放契约交叉组合。 -/
namespace SHITalgebra.L1.Metadata
open Owner
open Storage (Block)
open Unwind (ByteTree Piece Handler)
open E.Capability (Key Code)

-- 解析后的创建点以名字和槽定位。分配器的实际依赖仍由 Creation.History 核对。
structure Info where
  layout : Option Block := none
  release : Option Key := none
  deriving DecidableEq, Repr

structure Decl where
  name : Name
  slot : Slot
  info : Info
  deriving DecidableEq, Repr

-- 已解析的容器名与内部槽基址共同标识一组同构元素。布局仍逐实例固定。
structure Family where
  box : Name
  base : Nat
  release : Option Key
  deriving DecidableEq, Repr

def resolve (fs : List Family) (box : Name) (base : Nat) : Option Info := do
  let [d] := fs.filter (fun d => d.box == box && d.base == base) | none
  return {release := d.release}

-- 旧片段没有布局声明，在第一次窗口中固定布局。显式清单要求每个 C 唯一命中。
inductive Policy where
  | infer
  | declared (defs : List Decl)
  | families (defs : List Decl) (groups : List Family)

def Policy.lookup (p : Policy) (x : Name) (s : Slot) : Option Info := do
  match p with
  | .infer => return {}
  | .declared ds | .families ds .. =>
    let [d] := ds.filter (fun d => d.name == x && d.slot == s) | none
    return d.info

-- 只有由容器生成的 C 能够使用元素契约。普通指令不按槽号范围回退。
def Policy.elementInfo (p : Policy) (box : Name) (base : Nat) (x : Name) (s : Slot) : Option Info :=
  match p with
  | .families _ fs => resolve fs box base
  | _ => p.lookup x s

-- owner 可变，创建时的属性只读。observed 只记录旧片段首次得知的布局。
structure Row where
  owner : Name
  slot : Slot
  info : Info
  observed : Option Block
  deriving DecidableEq, Repr

abbrev World := List Row
abbrev Inventory := List (Slot × Block)

def find (w : World) (x : Name) := w.find? fun b => b.owner == x

def rename (x y : Name) (b : Row) : Row :=
  if b.owner = x then {b with owner := y} else b

def register (w : World) (x : Name) (s : Slot) (resolved : Option Info) :
    Option (World × Option Key) := do
  guard ((find w x).isNone && !w.any (fun b => b.slot == s))
  let info ← resolved
  guard (info.layout.all fun fresh =>
    w.all fun a => a.observed.all (Storage.Partition.apart fresh))
  return (⟨x,s,info,info.layout⟩ :: w,none)

def step (p : Policy) (w : World) : Instr → Option (World × Option Key)
  | .create x s _ => register w x s (p.lookup x s)
  | .move x y => do
    guard ((find w x).isSome && (find w y).isNone)
    return (w.map (rename x y),none)
  | .read x | .write x _ => do
    guard (find w x).isSome
    return (w,none)
  | .free x => do
    let b ← find w x
    return (w.filter (fun a => a.owner != x),b.info.release)

-- 整个存活清单都要与窗口一致，包括本次不访问的相邻槽。
def pin (live : Inventory) (b : Row) : Option Row := do
  let block ← live.lookup b.slot
  guard (b.observed.all (· == block))
  return {b with observed := some block}

def observe (w : World) (s : Slot) (b : Block) (live : Inventory) : Option World := do
  guard (live.length == w.length && live.lookup s == some b && w.any (fun r => r.slot == s))
  w.mapM (pin live)

variable {p : Policy} {w v : World} {x y : Name} {s : Slot} {k : Option Key}
  {r q : Row} {i : Instr} {live : Inventory} {b : Block}

def facts (r : Row) := (r.slot,r.info)

theorem inherit_move (ok : step p w (.move x y) = some (v,k)) :
    v.map facts = w.map facts ∧ k = none ∧
    ∀ a ∈ w, a.owner = x → {a with owner := y} ∈ v := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have same : facts ∘ rename x y = facts := by
    funext a; simp only [Function.comp_apply,rename]; split <;> rfl
  refine ⟨by rw [List.map_map,same],rfl,?_⟩
  intro a m h
  exact List.mem_map.mpr ⟨a,m,by simp [rename,h]⟩

theorem free_iff : step p w (.free x) = some (v,k) ↔
    ∃ a, find w x = some a ∧ w.filter (fun z => z.owner != x) = v ∧ a.info.release = k := by
  cases eq : find w x <;> simp [step,eq]

theorem pin_fixed (ok : pin live r = some q) :
    facts q = facts r ∧ live.lookup r.slot = q.observed ∧ q.observed.isSome ∧
    ∀ block, r.observed = some block → q.observed = some block := by
  obtain ⟨z,lookup,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨rfl,lookup,rfl,?_⟩
  intro block old
  simp [guard,old] at gate
  simp [gate]

theorem observed (ok : observe w s b live = some v) :
    v.map facts = w.map facts ∧
    ∀ a ∈ w, ∃ z ∈ v, pin live a = some z := by
  obtain ⟨_,gate,pass⟩ := Option.bind_eq_some_iff.mp ok
  clear ok gate
  induction w generalizing v with
  | nil => cases pass; exact ⟨rfl,by simp⟩
  | cons a w ih =>
    rw [List.mapM_cons] at pass
    obtain ⟨head,one,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨same,all⟩ := ih rest
    refine ⟨by simp [same,(pin_fixed one).1],?_⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨head,List.mem_cons_self,one⟩
    obtain ⟨a,inTail,hit⟩ := all _ m
    exact ⟨a,List.mem_cons_of_mem _ inTail,hit⟩

-- 同一槽不经过 F/C 就不能改变已知布局。使用投影，允许 owner 因移动而变化。
def atSlot (w : World) (s : Slot) :=
  w.filterMap fun a => if a.slot = s then some a.info else none

private theorem kept (mem : r ∈ w) (keep : (r.owner != x) = true)
    (unique : (w.map Row.slot).Nodup) :
    atSlot (w.filter fun z => z.owner != x) r.slot = atSlot w r.slot := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · have absent : ∀ z ∈ w, z.slot ≠ r.slot := by
        intro z hz eq; exact unique.1 (List.mem_map.mpr ⟨z,hz,eq⟩)
      have empty (l : World) (sub : l ⊆ w) : atSlot l r.slot = [] := by
        simp [atSlot,List.filterMap_eq_nil_iff]
        exact fun z m => absent z (sub m)
      have h := empty (w.filter fun z => z.owner != x) (fun _ m => (List.mem_filter.mp m).1)
      have e := empty w (List.Subset.refl w)
      unfold atSlot at *
      simp [keep,h,e]
    · have ne : a.slot ≠ r.slot := fun eq => unique.1 (List.mem_map.mpr ⟨r,tail,eq.symm⟩)
      have rest := ih tail unique.2
      unfold atSlot at *
      by_cases h : a.owner = x <;> simp [h,ne,rest]

theorem immutable (ok : step p w i = some (v,k))
    (alive : ∃ a ∈ w, a.slot = s) (remains : ∃ a ∈ v, a.slot = s)
    (unique : (w.map Row.slot).Nodup) : atSlot v s = atSlot w s := by
  cases i with
  | create x z n =>
    obtain ⟨_,g,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨a,m,rfl⟩ := alive
    have ne : z ≠ a.slot := by
      intro e
      have hit : w.any (fun b => b.slot == z) = true := List.any_eq_true.mpr ⟨a,m,by simp [e]⟩
      simp [guard,hit] at g
    simp [atSlot,ne]
  | move x y =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    unfold atSlot
    rw [List.filterMap_map]
    congr 1
    funext a
    simp only [Function.comp_apply,rename]; split <;> rfl
  | read | write =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq; rfl
  | free x =>
    obtain ⟨_,_,rfl,_⟩ := free_iff.mp ok
    obtain ⟨a,m,rfl⟩ := remains
    obtain ⟨mem,keep⟩ := List.mem_filter.mp m
    exact kept mem keep unique

abbrev Candidates := List World
abbrev Result := World × Option Key

-- 每个具体候选都得能走。共用一个清理点时只能发出同一请求。
def across (ws : Candidates) (act : World → Option Result) :
    Option (Candidates × Option Key) := do
  let rs ← ws.mapM act
  let head :: _ := rs | none
  guard (rs.all fun r => r.2 == head.2)
  return (rs.map Prod.fst,head.2)

variable {ws vs : Candidates} {act : World → Option Result}

private theorem reached {rs : List Result} (ok : ws.mapM act = some rs) (mem : w ∈ ws) :
    ∃ r ∈ rs, act w = some r := by
  induction ws generalizing rs with
  | nil => simp at mem
  | cons a tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,h,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,t,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨head,List.mem_cons_self,h⟩
    obtain ⟨z,inRest,hit⟩ := ih t m
    exact ⟨z,List.mem_cons_of_mem _ inRest,hit⟩

theorem across_sound (ok : across ws act = some (vs,k)) (mem : w ∈ ws) :
    ∃ v ∈ vs, act w = some (v,k) := by
  obtain ⟨rs,pass,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨z,key⟩,inside,hit⟩ := reached pass mem
  cases rs with
  | nil => simp at inside
  | cons h t =>
    obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have same : key = h.2 := by
      have all : (h :: t).all (fun r => r.2 == h.2) := by
        unfold guard at gate
        split at gate
        · assumption
        · contradiction
      exact eq_of_beq (List.all_eq_true.mp all _ inside)
    exact ⟨z,List.mem_map.mpr ⟨_,inside,rfl⟩,by rw [← same]; exact hit⟩

inductive Action where
  | op (i : Instr)
  | element (box : Name) (base : Nat) (x : Name) (s : Slot) (n : Nat)
  | window (s : Slot) (b : Block) (events : List Split.Event) (live : Inventory)
  | request (key : Key)
  | skip

def Action.run (a : Action) (p : Policy) (w : World) : Option Result :=
  match a with
  | .op i => step p w i
  | .element box base x s _ => register w x s (p.elementInfo box base x s)
  | .window s b _ live => return (← observe w s b live,none)
  | _ => some (w,none)

def Action.emit (a : Action) (key : Option Key) : Piece :=
  let piece := match a with
    | .op i => Piece.block [i]
    | .element _ _ x s n => Piece.block [.create x s n]
    | .window s b es live => {Piece.block [] with bytes := .window s b es live}
    | .request k => Piece.stmt (.invoke k)
    | .skip => Piece.block []
  match key with
  | none => piece
  | some k => (Piece.stmt (.invoke k)).seq piece

inductive Tree where
  | atom (a : Action)
  | seq (l r : Tree)
  | branch (l r : Tree)
  | loop (body : Tree)

def block : List Instr → Tree
  | [] => .atom .skip
  | [i] => .atom (.op i)
  | i :: rest => .seq (.atom (.op i)) (block rest)

def elementAction (box : Name) (base : Nat) : Instr → Action
  | .create x s n => .element box base x s n
  | i => .op i

def elementOps (box : Name) (base : Nat) : List Instr → Tree
  | [] => .atom .skip
  | i :: rest => .seq (.atom (elementAction box base i)) (elementOps box base rest)

-- 只接受顺序投影的已展开指令。纯词法子树可以整体没有字节窗口。
def parse (bytes : ByteTree) : Code → Option Tree
  | .resource (.block ops) =>
    match bytes, ops with
    | .empty, _ => some (block ops)
    | .elements box base, _ => some (elementOps box base ops)
    | .window s b es live, [] => some (.atom (.window s b es live))
    | _, _ => none
  | .request key => match bytes with
    | .empty => some (.atom (.request key))
    | _ => none
  | .seq a b => match bytes with
    | .seq l r => return .seq (← parse l a) (← parse r b)
    | .empty => return .seq (← parse .empty a) (← parse .empty b)
    | _ => none
  | .branch a b => match bytes with
    | .branch l r => return .branch (← parse l a) (← parse r b)
    | .empty => return .branch (← parse .empty a) (← parse .empty b)
    | _ => none
  | .loop a => match bytes with
    | .loop body => return .loop (← parse body a)
    | .empty => return .loop (← parse .empty a)
    | _ => none
  | _ => none

def union (l r : Candidates) := (l ++ r).eraseDups

@[simp] theorem mem_union {l r : Candidates} : w ∈ union l r ↔ w ∈ l ∨ w ∈ r := by
  simp [union]

-- 最多扩张一次。回边必须落在已验证的候选内，不能丢掉零轮入口。
def walk (p : Policy) (ws : Candidates) : Tree → Option (Candidates × Piece)
  | .atom a => do
    let (vs,key) ← across ws (a.run p)
    return (vs,a.emit key)
  | .seq a b => do
    let (mid,first) ← walk p ws a
    let (out,last) ← walk p mid b
    return (out,first.seq last)
  | .branch a b => do
    let (l,first) ← walk p ws a
    let (r,last) ← walk p ws b
    return (union l r,first.branch last)
  | .loop body => do
    let (first,q) ← walk p ws body
    if first ⊆ ws then return (ws,q.repeatBody)
    let inv := union ws first
    let (back,r) ← walk p inv body
    guard (back ⊆ inv)
    return (inv,r.repeatBody)

inductive Certified (p : Policy) : Candidates → Tree → Candidates → Piece → Prop where
  | atom {a : Action} {ws vs k} :
      (∀ w ∈ ws, ∃ v ∈ vs, a.run p w = some (v,k)) →
      Certified p ws (.atom a) vs (a.emit k)
  | seq {ws a mid q b vs t} : Certified p ws a mid q → Certified p mid b vs t →
      Certified p ws (.seq a b) vs (q.seq t)
  | branch {ws a l q b r t} : Certified p ws a l q → Certified p ws b r t →
      Certified p ws (.branch a b) (union l r) (q.branch t)
  | loop {ws inv a back q} : ws ⊆ inv → Certified p inv a back q → back ⊆ inv →
      Certified p ws (.loop a) inv q.repeatBody

variable {tree : Tree} {piece : Piece}

theorem verified (ok : walk p ws tree = some (vs,piece)) :
    Certified p ws tree vs piece := by
  induction tree generalizing ws vs piece with
  | atom a =>
    obtain ⟨⟨_,_⟩,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .atom fun _ m => across_sound pass m
  | seq a b ih jh | branch a b ih jh =>
    obtain ⟨⟨_,_⟩,pass,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,next,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    first | exact .seq (ih pass) (jh next) | exact .branch (ih pass) (jh next)
  | loop a ih =>
    obtain ⟨⟨first,q⟩,pass,more⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at more
    split at more
    · cases more
      exact .loop (List.Subset.refl _) (ih pass) (by assumption)
    obtain ⟨⟨back,r⟩,next,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    refine .loop (fun _ m => mem_union.mpr (.inl m)) (ih next) ?_
    unfold guard at gate
    split at gate
    · assumption
    · contradiction

-- 执行任一有限控制路径，循环可取任意有限轮。
inductive Path : Tree → List Action → Prop where
  | atom : Path (.atom a) [a]
  | seq {a b xs ys} : Path a xs → Path b ys → Path (.seq a b) (xs ++ ys)
  | left {a b xs} : Path a xs → Path (.branch a b) xs
  | right {a b xs} : Path b xs → Path (.branch a b) xs
  | stop : Path (.loop a) []
  | again {a xs ys} : Path a xs → Path (.loop a) ys → Path (.loop a) (xs ++ ys)

def execute (p : Policy) (host : List Key) (w : World) (xs : List Action) :=
  xs.foldlM (fun st a => do
    let (next,key) ← a.run p st
    guard (key.all (host.contains ·))
    return next) w

theorem Certified.path {xs} (cert : Certified p ws tree vs piece)
    (path : Path tree xs) (mem : w ∈ ws) {host : List Key}
    (auth : piece.code.needs ⊆ host) :
    ∃ v ∈ vs, execute p host w xs = some v := by
  induction path generalizing ws vs piece w with
  | atom =>
    cases cert with
    | @atom a _ _ key all =>
      obtain ⟨v,m,h⟩ := all w mem
      have grant : key.all (host.contains ·) = true := by
        cases key with
        | none => rfl
        | some k =>
          have hit : k ∈ host := auth (by simp [Action.emit,Piece.seq,Piece.stmt,L1.lower,Code.needs])
          simp [hit]
      exact ⟨v,m,by simp at grant; simp [execute,h,guard,grant]⟩
  | seq _ _ ih jh =>
    cases cert with
    | seq l r =>
      obtain ⟨u,m,h⟩ := ih l mem (fun _ i => auth (List.mem_append_left _ i))
      obtain ⟨v,n,t⟩ := jh r m (fun _ i => auth (List.mem_append_right _ i))
      exact ⟨v,n,by unfold execute at *; rw [List.foldlM_append,h]; exact t⟩
  | left _ ih =>
    cases cert with
    | branch l _ =>
      obtain ⟨v,m,h⟩ := ih l mem (fun _ i => auth (List.mem_append_left _ i))
      exact ⟨v,mem_union.mpr (.inl m),h⟩
  | right _ ih =>
    cases cert with
    | branch _ r =>
      obtain ⟨v,m,h⟩ := ih r mem (fun _ i => auth (List.mem_append_right _ i))
      exact ⟨v,mem_union.mpr (.inr m),h⟩
  | stop =>
    cases cert with
    | loop sub _ _ => exact ⟨_,sub mem,rfl⟩
  | again _ _ ih jh =>
    cases cert with
    | loop sub body closed =>
      obtain ⟨u,m,h⟩ := ih body (sub mem) auth
      obtain ⟨v,n,t⟩ := jh (.loop (List.Subset.refl _) body closed) (closed m) auth
      exact ⟨v,n,by unfold execute at *; rw [List.foldlM_append,h]; exact t⟩

def assemble (p : Policy) (raw : Piece) : Option Piece := do
  let tree ← parse raw.bytes raw.code
  let (out,compiled) ← walk p [[]] tree
  guard (out.all List.isEmpty)
  return compiled

theorem assembled {raw : Piece} (ok : assemble p raw = some piece) :
    ∃ t vs, parse raw.bytes raw.code = some t ∧ Certified p [[]] t vs piece ∧
      ∀ host, piece.code.needs ⊆ host → ∀ xs, Path t xs → execute p host [] xs = some [] := by
  obtain ⟨t,parsed,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨out,q⟩,built,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  refine ⟨_,_,parsed,verified built,?_⟩
  intro host auth xs path
  obtain ⟨v,m,h⟩ := (verified built).path path List.mem_cons_self auth
  have zero : out.all List.isEmpty := by
    unfold guard at gate
    split at gate
    · assumption
    · contradiction
  have empty := List.all_eq_true.mp zero v m
  cases v <;> first | exact h | contradiction

variable {host : List Key} {hs : Dispatch.Cases Handler} {body : Unified.Body} {ds : List Decl}

-- 调度及通信检查先产生实际的 Move / F，再沿该片段传播创建信息。
def attachPolicy (host : List Key) (p : Policy) (raw : Piece) : Option Piece := do
  let q ← assemble p raw
  let plan ← E.Capability.check host q.code
  return {q with plan}

theorem attachedPolicy {raw : Piece} (ok : attachPolicy host p raw = some piece) :
    E.Capability.check host piece.code = some piece.plan ∧
    ∃ q, assemble p raw = some q ∧
      piece.code = q.code ∧ piece.bytes = q.bytes := by
  obtain ⟨q,added,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨plan,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨pass,q,added,rfl,rfl⟩

def attachDecls (host : List Key) (ds : List Decl) := attachPolicy host (.declared ds)

theorem attached {raw : Piece} (ok : attachDecls host ds raw = some piece) :
    E.Capability.check host piece.code = some piece.plan ∧
    ∃ q, assemble (.declared ds) raw = some q ∧
      piece.code = q.code ∧ piece.bytes = q.bytes :=
  attachedPolicy ok

def lower (host : List Key) (hs : Dispatch.Cases Handler) (ds : List Decl)
    (body : Unified.Body) : Option Piece :=
  (Unified.lower host hs body).bind (attachDecls host ds)

theorem checked (ok : lower host hs ds body = some piece) :
    E.Capability.check host piece.code = some piece.plan ∧
    ∃ raw q, Unified.lower host hs body = some raw ∧ assemble (.declared ds) raw = some q ∧
      piece.code = q.code ∧ piece.bytes = q.bytes := by
  obtain ⟨raw,base,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pass,q,added,code,bytes⟩ := attached more
  exact ⟨pass,raw,q,base,added,code,bytes⟩

def hasWindow : ByteTree → Bool
  | .empty | .elements .. => false
  | .window .. => true
  | .seq a b | .branch a b => hasWindow a || hasWindow b
  | .loop a => hasWindow a

-- 无清单的窗口仍须连续，保留原计划以复用源路径回放证明。
def consistent (raw : Piece) : Bool :=
  !hasWindow raw.bytes || (assemble .infer raw).isSome

end SHITalgebra.L1.Metadata
