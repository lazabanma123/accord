import SHITalgebra.Derived.L1.L1StaticJoin

/-! 共用后段之前合并等价候选，末端分支仍可各自清理。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner
open E.Capability (Key Code)
open Unwind (Piece ByteTree)

variable {host : List Key} {p : Policy} {f g : E.State} {xs ys : List Instr}
  {t : Tree} {a : Action} {w : World} {c : Code} {bytes : ByteTree}

def supports (host : List Key) (p : Policy) : Tree → Bool
  | .atom a => covered host p a
  | .seq a b => supports host p a && supports host p b
  | .branch a b => supports host p a && supports host p b
  | .loop b => supports host p b

theorem split_ops (h : f.advance (xs ++ ys) = some g) :
    ∃ k, f.advance xs = some k ∧ k.advance ys = some g := by
  rw [Frame.advance_iff,eval_append] at h
  obtain ⟨⟨e,t⟩,a,b⟩ := Option.bind_eq_some_iff.mp h
  unfold Frame.advance
  split
  · rename_i bad; simp [a] at bad
  · rename_i ok
    rw [a] at ok
    cases ok
    exact ⟨_,rfl,Frame.advance_iff.mpr b⟩

theorem block_typed (h : f.advance xs = some g) : typed f g (block xs) := by
  induction xs generalizing f with
  | nil => exact h
  | cons i rest ih =>
    cases rest with
    | nil => exact h
    | cons j l =>
      obtain ⟨m,one,more⟩ := split_ops (xs := [i]) (ys := j :: l) h
      exact ⟨m,one,ih more⟩

theorem elements_typed (box : Name) (base : Nat) (h : f.advance xs = some g) :
    typed f g (elementOps box base xs) := by
  induction xs generalizing f with
  | nil => exact h
  | cons i rest ih =>
    obtain ⟨m,one,more⟩ := split_ops (xs := [i]) (ys := rest) h
    exact ⟨m,by cases i <;> exact one,ih more⟩

theorem block_iff : E.Member f (.block xs) g ↔ f.advance xs = some g := by
  cases h : f.advance xs <;> simp [E.Member,E.build,h]

theorem parsed (ok : parse bytes c = some t)
    (mem : E.Member f c.resources g) (yes : supports host p t) : typed f g t := by
  induction c generalizing bytes t f g with
  | resource r =>
    cases r with
    | block xs =>
      have h := block_iff.mp mem
      cases bytes with
      | empty => cases ok; exact block_typed h
      | elements => cases ok; exact elements_typed _ _ h
      | _ => cases xs <;> cases ok <;> contradiction
    | _ => contradiction
  | request k =>
    cases bytes <;> cases ok
    exact block_iff.mp mem
  | seq a b ih jh =>
    obtain ⟨m,l,r⟩ := E.seq_iff.mp mem
    cases bytes <;> try contradiction
    all_goals
      obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,two,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨m,ih one l u,jh two r v⟩
  | branch a b ih jh =>
    obtain ⟨l,r⟩ := E.branch_iff.mp mem
    cases bytes <;> try contradiction
    all_goals
      obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,two,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      simp only [supports,Bool.and_eq_true] at yes
      exact ⟨ih one l yes.1,jh two r yes.2⟩
  | loop a ih =>
    obtain ⟨eq,body⟩ := E.loop_iff.mp mem
    cases bytes <;> try contradiction
    all_goals
      obtain ⟨_,one,ret⟩ := Option.bind_eq_some_iff.mp ok
      cases ret
      exact ⟨eq,ih one body yes⟩

theorem atom_step (ok : Fits host f.env w) (grant : covered host p a)
    (h : f.advance a.ops = some g) :
    ∃ v k, a.run p w = some (v,k) ∧ Fits host g.env v ∧ k.all (host.contains ·) := by
  cases a with
  | op i => exact sync (i := i) ok grant h
  | element box base x s n =>
    obtain ⟨_,step,last⟩ := sync_element (box := box) (base := base) (x := x) (s := s)
      (n := n) ok grant h
    exact ⟨_,_,step,last,rfl⟩
  | window => contradiction
  | request | skip =>
    have same : f = g := by
      have H : f.advance [] = some f := Frame.advance_iff.mpr rfl
      exact Option.some.inj (H.symm.trans h)
    subst g
    exact ⟨w,none,rfl,ok,rfl⟩

structure Good (host : List Key) (f g : E.State) (q : Piece) : Prop where
  member : E.Member f q.code.resources g
  auth : q.code.needs ⊆ host
  plain : hasWindow q.bytes = false

theorem emitted {k : Option Key} (grant : covered host p a)
    (h : f.advance a.ops = some g) (key : k.all (host.contains ·)) :
    Good host f g (a.emit k) := by
  have base : Good host f g (a.emit none) := by
    cases a <;> try contradiction
    all_goals refine ⟨block_iff.mpr h,?_,rfl⟩
    all_goals simp_all [Action.emit,Piece.block,Piece.stmt,L1.lower,Code.needs,covered]
  cases k with
  | none => exact base
  | some k =>
    change Good host f g ((Piece.stmt (.invoke k)).seq (a.emit none))
    refine ⟨E.seq_iff.mpr ⟨f,block_iff.mpr (Frame.advance_iff.mpr rfl),base.member⟩,?_,base.plain⟩
    simp [Piece.seq,Piece.stmt,L1.lower,Code.needs,base.auth] at *
    exact key

theorem combined {u v : Piece} {m : E.State}
    (l : Good host f m u) (r : Good host m g v) : Good host f g (u.seq v) :=
  ⟨E.seq_iff.mpr ⟨_,l.member,r.member⟩,List.append_subset.mpr ⟨l.auth,r.auth⟩,
    by simp [Piece.seq,hasWindow,l.plain,r.plain]⟩

private theorem paired {u v : Piece} (l : Good host f g u) (r : Good host f g v) :
    Good host f g (u.branch v) :=
  ⟨E.branch_iff.mpr ⟨l.member,r.member⟩,List.append_subset.mpr ⟨l.auth,r.auth⟩,
    by simp [Piece.branch,hasWindow,l.plain,r.plain]⟩

theorem walked (ok : Fits host f.env w)
    (grant : supports host p t) (h : typed f g t) (validSpan : (span t).valid)
    (sub : (span t).needsSubset → SubLive g f) :
    ∃ vs q, walk p [w] t = some (vs,q) ∧ Good host f g q ∧
      (∀ v ∈ vs, Fits host g.env v ∧ Effect (span t) w v) ∧
      Canonical vs ∧ ((span t).fork = false → ∃ v, vs = [v]) := by
  induction t generalizing w f g with
  | atom a =>
    obtain ⟨v,k,step,last,key⟩ := atom_step (a := a) ok grant h
    have post : Fits host g.env v ∧ Effect (span (.atom a)) w v :=
      ⟨last,effect (a := a) ok grant step⟩
    refine ⟨[v],a.emit k,?_,emitted (p := p) grant h key,by simpa using post,.one _,fun _ => ⟨_,rfl⟩⟩
    simp [walk,across,step,guard]
  | seq a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp grant
    obtain ⟨m,first,second⟩ := h
    obtain ⟨validL,validR,subL,subR,ord,bound⟩ := split_join first second validSpan sub
    obtain ⟨_,u,one,left,fit,shape,unique⟩ := ih ok l first validL subL
    obtain ⟨v,rfl⟩ := joined ok fit shape unique ord bound
    obtain ⟨mid,eff⟩ := fit v List.mem_cons_self
    obtain ⟨vs,q,two,right,after,endpt⟩ := jh mid r second validR subR
    exact ⟨vs,u.seq q,by simp [walk,one,two],combined left right,
      fun z m => ⟨(after z m).1,eff.seq (after z m).2⟩,endpt⟩
  | branch a b ih jh =>
    simp only [supports,Bool.and_eq_true] at grant
    obtain ⟨validL,validR⟩ := Bool.and_eq_true_iff.mp validSpan
    obtain ⟨l,u,one,left,fit,cl,_⟩ := ih ok grant.1 h.1 validL
      (fun x => sub (by simp [span,Span.branch,x]))
    obtain ⟨r,v,two,right,last,cr,_⟩ := jh ok grant.2 h.2 validR
      (fun x => sub (by simp [span,Span.branch,x]))
    refine ⟨union l r,u.branch v,by simp [walk,one,two],paired left right,?_,cl.merge cr,
      fun eq => by contradiction⟩
    intro z m
    rcases mem_union.mp m with hl | hr
    · exact ⟨(fit z hl).1,Effect.branch (.inl (fit z hl).2)⟩
    · exact ⟨(last z hr).1,Effect.branch (.inr (last z hr).2)⟩
  | loop b ih =>
    obtain ⟨rfl,typedBody⟩ := h
    obtain ⟨valid,ordered⟩ := Bool.and_eq_true_iff.mp validSpan
    obtain ⟨back,q,pass,body,out,_⟩ := ih ok grant typedBody valid (fun _ _ => id)
    have sub : back ⊆ [w] := by
      intro v m
      have eq := (out v m).2.restore ordered ok (out v m).1
      exact List.mem_singleton.mpr eq
    refine ⟨[w],q.repeatBody,?_,⟨E.loop_iff.mpr ⟨rfl,body.member⟩,body.auth,body.plain⟩,
      ?_,.one _,fun _ => ⟨_,rfl⟩⟩
    · simp [walk,pass,sub]
    · intro v m
      cases List.mem_singleton.mp m
      exact ⟨ok,.identity _ _⟩

-- 这个条件可直接在已擦除输入的整槽代码上计算。
def supported (host : List Key) (p : Policy) (q : Piece) :=
  (parse q.bytes q.code).any (supports host p)

theorem attach {raw : Piece} (pass : E.Capability.check host raw.code = some raw.plan)
    (ready : supported host p raw)
    (validSpan : ∀ t, parse raw.bytes raw.code = some t → (span t).valid = true) :
    ∃ q, attachPolicy host p raw = some q ∧ consistent q := by
  obtain ⟨t,tree,grant⟩ := (Option.any_eq_true ..).mp ready
  have first := E.Program.check_iff.mp (E.Capability.checked.mp pass).1
  have valid := parsed tree ⟨_,first⟩ grant
  obtain ⟨vs,q,ran,good,last,_⟩ := walked (start host) grant valid (validSpan t tree) (fun _ _ => id)
  have closed : vs.all List.isEmpty = true := List.all_eq_true.mpr fun v m => by
    rw [(last v m).1.finished]; rfl
  have built : assemble p raw = some q := by
    refine Option.bind_eq_some_iff.mpr ⟨_,tree,Option.bind_eq_some_iff.mpr ⟨_,ran,?_⟩⟩
    dsimp only
    rw [closed]
    rfl
  obtain ⟨plan,check⟩ := good.member
  have final := E.Capability.checked.mpr ⟨E.Program.check_iff.mpr check,fun _ m => good.auth m⟩
  exact ⟨{q with plan},by simp [attachPolicy,built,final],by simp [consistent,good.plain]⟩

end SHITalgebra.L1.Metadata.Static
