import SHITalgebra.Derived.L1.L1UnifiedProgram
import SHITalgebra.Derived.L1.L1UnifiedRoute

/-! 原计划的完整执行经插入清理请求后，走相同的分支和循环。
    建立按动作排列的记录，区分原请求和随当前所有者产生的清理请求。 -/
namespace SHITalgebra.L1.Metadata
open Owner
open Unwind (Piece ByteTree)
open E.Capability (Key Code Trace)

def Action.ops : Action → List Instr
  | .op i => [i]
  | .element _ _ x s n => [.create x s n]
  | _ => []

def Action.keys : Action → List Key
  | .request k => [k]
  | _ => []

variable {c : Code} {plan : E.Plan} {t : Tree} {xs : List Instr} {ks : List Key}
  {f g : E.State} {bytes : ByteTree} {full : Bool}

def Projects (t : Tree) (xs : List Instr) (ks : List Key) :=
  ∃ actions, Path t actions ∧ actions.flatMap Action.ops = xs ∧ actions.flatMap Action.keys = ks

private theorem block_path (ops : List Instr) : Projects (block ops) ops [] := by
  induction ops with
  | nil => exact ⟨_,.atom,rfl,rfl⟩
  | cons i l ih =>
    cases l with
    | nil => exact ⟨_,.atom,rfl,rfl⟩
    | cons j tail =>
      obtain ⟨a,path,ops,keys⟩ := ih
      exact ⟨_,.seq .atom path,by simp [Action.ops,ops],by simp [Action.keys,keys]⟩

private theorem elements_path (box : Name) (base : Nat) (ops : List Instr) :
    Projects (elementOps box base ops) ops [] := by
  induction ops with
  | nil => exact ⟨_,.atom,rfl,rfl⟩
  | cons i tail ih =>
    obtain ⟨a,path,eq,ks⟩ := ih
    refine ⟨_,.seq .atom path,?_,?_⟩ <;> cases i <;>
      simp [elementAction,Action.ops,Action.keys,eq,ks]

private theorem from_block {ops : List Instr}
    (built : E.build f (.block ops) = some (g,plan))
    (seen : E.Observe plan xs true) (parsed : parse bytes (.resource (.block ops)) = some t) :
    Projects t xs [] := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  cases seen
  cases bytes with
  | empty => cases parsed; exact block_path _
  | elements => cases parsed; exact elements_path _ _ _
  | window =>
    cases xs with
    | nil => cases parsed; exact ⟨_,.atom,rfl,rfl⟩
    | cons => contradiction
  | _ => cases xs <;> contradiction

private theorem unfold_seq {a b : Code} (ok : parse bytes (.seq a b) = some t) :
    ∃ l r u v, parse l a = some u ∧ parse r b = some v ∧ t = .seq u v := by
  cases bytes <;> try contradiction
  all_goals
    obtain ⟨u,x,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,y,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨_,_,_,_,x,y,rfl⟩

private theorem unfold_branch {a b : Code} (ok : parse bytes (.branch a b) = some t) :
    ∃ l r u v, parse l a = some u ∧ parse r b = some v ∧ t = .branch u v := by
  cases bytes <;> try contradiction
  all_goals
    obtain ⟨u,x,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,y,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨_,_,_,_,x,y,rfl⟩

private theorem unfold_loop {a : Code} (ok : parse bytes (.loop a) = some t) :
    ∃ l u, parse l a = some u ∧ t = .loop u := by
  cases bytes <;> try contradiction
  all_goals
    obtain ⟨u,x,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨_,_,x,rfl⟩

private theorem project_trace (run : Trace c plan xs ks full) (done : full = true)
    (built : E.build f c.resources = some (g,plan)) (parsed : parse bytes c = some t) :
    Projects t xs ks := by
  induction run generalizing f g t bytes with
  | @resource p _ _ _ seen =>
    subst_vars
    cases p with
    | block => exact from_block built seen parsed
    | _ => contradiction
  | pause | first | inside => contradiction
  | issued =>
    cases bytes <;> try contradiction
    cases parsed
    exact ⟨_,.atom,rfl,rfl⟩
  | left _ ih | right _ ih =>
    obtain ⟨_,_,_,_,hl,hr,rfl⟩ := unfold_branch parsed
    obtain ⟨⟨_,_⟩,l,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨_,_⟩,r,eq⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    first
    | obtain ⟨_,path,a,b⟩ := ih done l hl; exact ⟨_,.left path,a,b⟩
    | obtain ⟨_,path,a,b⟩ := ih done r hr; exact ⟨_,.right path,a,b⟩
  | next _ _ ih jh =>
    obtain ⟨_,_,_,_,hl,hr,rfl⟩ := unfold_seq parsed
    obtain ⟨⟨_,_⟩,l,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨_,_⟩,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,left,a,b⟩ := ih rfl l hl
    obtain ⟨_,right,d,e⟩ := jh done r hr
    exact ⟨_,.seq left right,by simp [a,d],by simp [b,e]⟩
  | stop =>
    obtain ⟨_,_,_,rfl⟩ := unfold_loop parsed
    exact ⟨_,.stop,rfl,rfl⟩
  | again _ _ ih jh =>
    obtain ⟨_,_,hb,rfl⟩ := unfold_loop parsed
    obtain ⟨⟨_,_⟩,body,eq⟩ := Option.bind_eq_some_iff.mp built
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    obtain ⟨_,head,a,b⟩ := ih rfl body hb
    obtain ⟨_,tail,d,e⟩ := jh done built parsed
    exact ⟨_,.again head tail,by simp [a,d],by simp [b,e]⟩

-- 一条记录保留同一个动作和它在当时实际获得的清理键。
structure Entry where
  action : Action
  release : Option Key

def Entry.requests (e : Entry) := e.release.toList ++ e.action.keys

inductive Records (p : Policy) : World → List Entry → World → Prop where
  | nil : Records p w [] w
  | cons {a : Action} {w m v key tail} : a.run p w = some (m,key) →
      Records p m tail v → Records p w (⟨a,key⟩ :: tail) v

variable {p : Policy} {w v u : World} {log other : List Entry}

theorem Records.append (l : Records p w log v) (r : Records p v other u) :
    Records p w (log ++ other) u := by
  induction l with
  | nil => exact r
  | cons first _ ih => exact .cons first (ih r)

theorem Records.request {a : Action} {k : Key}
    (h : Records p w (⟨a,some k⟩ :: log) v) :
    ∃ x row, a = .op (.free x) ∧ find w x = some row ∧ row.info.release = some k := by
  cases h with
  | cons one _ =>
    cases a with
    | op i =>
      cases i with
      | free x =>
        obtain ⟨r,hit,_,key⟩ := (free_iff (p := p)).mp one
        exact ⟨x,r,rfl,hit,key⟩
      | create =>
        obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
      | _ => obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp one; cases eq
    | element =>
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
    | window => obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp one; cases eq
    | _ => cases one

private theorem basic {ops : List Instr} (ok : E.build f (.block ops) = some (g,plan)) :
    plan = .block ops := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq; rfl

private theorem seq_built {a b : E.Program} (ok : E.build f (.seq a b) = some (g,plan)) :
    ∃ m l r, E.build f a = some (m,l) ∧ E.build m b = some (g,r) ∧ plan = .seq l r := by
  obtain ⟨⟨_,_⟩,x,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,y,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨_,_,_,x,y,rfl⟩

private theorem emit_atom {a : Action} {k : Option Key}
    (built : E.build f (a.emit k).code.resources = some (g,plan)) :
    Trace (a.emit k).code plan a.ops (Entry.requests ⟨a,k⟩) true := by
  cases k with
  | none =>
    cases a <;> simp only [Action.emit,Piece.stmt,Piece.block,L1.lower,Code.resources] at built
    all_goals rw [basic built]
    all_goals first | exact .issued | exact .resource .done
  | some key =>
    simp only [Action.emit,Piece.seq,Piece.stmt,L1.lower,Code.resources] at built
    obtain ⟨_,_,_,h,b,rfl⟩ := seq_built built
    rw [basic h]
    cases a <;> simp only [Piece.block,Code.resources] at b
    all_goals rw [basic b]
    all_goals first | exact .next .issued .issued | exact .next .issued (.resource .done)

variable {q : Piece} {ws vs : Candidates} {actions : List Action}

theorem Certified.replay (cert : Certified p ws t vs q) (path : Path t actions)
    (mem : w ∈ ws) (built : E.build f q.code.resources = some (g,plan)) :
    ∃ v ∈ vs, ∃ log, log.map Entry.action = actions ∧ Records p w log v ∧
      Trace q.code plan (actions.flatMap Action.ops) (log.flatMap Entry.requests) true := by
  induction path generalizing ws vs q w f g plan with
  | atom =>
    cases cert with
    | atom all =>
      obtain ⟨v,m,one⟩ := all w mem
      refine ⟨v,m,[_],rfl,.cons one .nil,?_⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact emit_atom built
  | seq _ _ ih jh =>
    cases cert with
    | seq l r =>
      rw [Piece.seq,Code.resources] at built
      obtain ⟨_,_,_,a,b,rfl⟩ := seq_built built
      obtain ⟨_,m,x,px,rx,tx⟩ := ih l mem a
      obtain ⟨v,n,y,py,ry,ty⟩ := jh r m b
      exact ⟨v,n,x ++ y,by simp [px,py],rx.append ry,by
        rw [List.flatMap_append,List.flatMap_append]; exact .next tx ty⟩
  | left _ ih | right _ ih =>
    cases cert with
    | branch l r =>
      obtain ⟨⟨_,_⟩,a,more⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨⟨_,_⟩,b,eq⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at eq
      split at eq <;> try contradiction
      cases eq
      first
      | obtain ⟨v,m,x,h,recx,seen⟩ := ih l mem a
        exact ⟨v,mem_union.mpr (.inl m),x,h,recx,.left seen⟩
      | obtain ⟨v,m,x,h,recx,seen⟩ := ih r mem b
        exact ⟨v,mem_union.mpr (.inr m),x,h,recx,.right seen⟩
  | stop =>
    cases cert with
    | loop sub _ _ =>
      obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp built
      dsimp only at eq
      split at eq <;> try contradiction
      cases eq
      exact ⟨_,sub mem,[],rfl,.nil,.stop⟩
  | again _ _ ih jh =>
    cases cert with
    | loop sub body close =>
      obtain ⟨⟨_,_⟩,a,eq⟩ := Option.bind_eq_some_iff.mp built
      dsimp only at eq
      split at eq <;> try contradiction
      cases eq
      obtain ⟨_,m,x,px,rx,tx⟩ := ih body (sub mem) a
      obtain ⟨v,n,y,py,ry,ty⟩ := jh (.loop (List.Subset.refl _) body close) (close m) built
      exact ⟨v,n,x ++ y,by simp [px,py],rx.append ry,by
        rw [List.flatMap_append,List.flatMap_append]; exact .again tx ty⟩

variable {parent child : List Key} {ds : List Decl} {raw : Piece}

-- 操作序列完全相同。过滤记录中新增的清理请求即可得到原请求序列。
structure PreservedFor (p : Policy) (raw : Piece) (xs : List Instr)
    (ks : List Key) (log : List Entry) : Prop where
  path : ∃ t, parse raw.bytes raw.code = some t ∧ Path t (log.map Entry.action)
  ops : (log.map Entry.action).flatMap Action.ops = xs
  original : (log.map Entry.action).flatMap Action.keys = ks
  balanced : Records p [] log []

theorem replayFor (base : E.Capability.check parent raw.code = some raw.plan)
    (added : attachPolicy parent p raw = some q) (run : Trace raw.code raw.plan xs ks true) :
    ∃ log, PreservedFor p raw xs ks log ∧ Trace q.code q.plan xs (log.flatMap Entry.requests) true := by
  obtain ⟨ok,compiled,pass,code,_⟩ := attachedPolicy added
  obtain ⟨t,parsed,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨out,tmp⟩,walked,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have first := E.Program.check_iff.mp (E.Capability.checked.mp base).1
  have last := E.Program.check_iff.mp (E.Capability.checked.mp ok).1
  rw [code] at last
  obtain ⟨actions,path,ops,keys⟩ := project_trace run rfl first parsed
  obtain ⟨v,m,log,acts,recx,seen⟩ := (verified walked).replay path List.mem_cons_self last
  have zero : out.all List.isEmpty := by
    unfold guard at gate
    split at gate
    · assumption
    · contradiction
  have empty := List.all_eq_true.mp zero v m
  cases v with
  | cons => contradiction
  | nil =>
    refine ⟨log,⟨⟨t,parsed,by rw [acts]; exact path⟩,by rw [acts,ops],by rw [acts,keys],recx⟩,?_⟩
    rw [code,← ops]
    exact seen

abbrev Preserved (ds : List Decl) := PreservedFor (.declared ds)

theorem replay (base : E.Capability.check parent raw.code = some raw.plan)
    (added : attachDecls parent ds raw = some q) (run : Trace raw.code raw.plan xs ks true) :
    ∃ log, Preserved ds raw xs ks log ∧ Trace q.code q.plan xs (log.flatMap Entry.requests) true :=
  replayFor base added run

open Unified
variable {hs : Dispatch.Cases Unwind.Handler} {src : Unified.Fragment} {out : Output}

theorem annotated_run
    (pass : Program.lower parent child hs (.part (.annotated ds src)) = some out)
    (base : src.raw parent hs = some raw) (run : Trace raw.code raw.plan xs ks true) :
    ∃ log, Preserved ds raw xs ks log ∧
      out.Run xs ((log.flatMap Entry.requests).map (Spawn.mark .parent)) := by
  obtain ⟨_,frag,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨_,hit,added⟩ := Unified.Fragment.annotated_ok frag
  rw [base] at hit
  cases hit
  obtain ⟨log,h,seen⟩ := replay (Unified.Fragment.raw_checked base) added run
  exact ⟨log,h,.part seen⟩

-- 已解析 Body 的源路径也可以直接转到加入清单后的闭合入口。
theorem managed_route {body : Body} {ys js tag value}
    (pass : Program.lower parent child hs (.part (.managed ds body)) = some out)
    (path : Route body xs ks (.ret tag value)) (use : Run (hs.get tag).body ys js) :
    ∃ raw ops handoff cleanup log,
      Unified.lower parent hs body = some raw ∧ Resume.source ops = xs ∧
      let all := ops ++ (handoff ++ (ys ++ cleanup))
      Preserved ds raw all (ks ++ js) log ∧
      out.Run all ((log.flatMap Entry.requests).map (Spawn.mark .parent)) := by
  obtain ⟨_,frag,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨raw,base,_⟩ := Unified.Fragment.annotated_ok (u := .body body) frag
  obtain ⟨ops,handoff,cleanup,src,seen,_⟩ := Unified.coverage (body := body) base path use
  obtain ⟨log,h,run⟩ := annotated_run (src := .body body) pass base seen
  exact ⟨raw,ops,handoff,cleanup,log,base,src,h,run⟩

theorem dynamic_route {body : Body} {ys js tag value} {fs : List Family}
    (pass : Program.lower parent child hs (.part (.dynamic ds fs body)) = some out)
    (path : Route body xs ks (.ret tag value)) (use : Run (hs.get tag).body ys js) :
    ∃ raw ops handoff cleanup log,
      Unified.lower parent hs body = some raw ∧ Resume.source ops = xs ∧
      let all := ops ++ (handoff ++ (ys ++ cleanup))
      PreservedFor (.families ds fs) raw all (ks ++ js) log ∧
      out.Run all ((log.flatMap Entry.requests).map (Spawn.mark .parent)) := by
  obtain ⟨_,frag,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨_,raw,base,added⟩ := Unified.Fragment.dynamic_ok frag
  obtain ⟨ops,handoff,cleanup,src,seen,_⟩ := Unified.coverage base path use
  obtain ⟨log,h,run⟩ := replayFor (Unified.checked base) added seen
  exact ⟨raw,ops,handoff,cleanup,log,base,src,h,.part run⟩

end SHITalgebra.L1.Metadata
