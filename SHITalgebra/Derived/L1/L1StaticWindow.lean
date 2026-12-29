import SHITalgebra.Derived.L1.L1StaticAudit

/-! 直线段在声明和推断两张实例表上同步前进。插入的授权请求不改变布局。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context)
open E.Capability (Key)

variable {host : List Key} {p : Policy} {f g : E.State} {w v i j : World} {t : Tree}
  {a : Action} {k : Option Key} {q : Piece} {vs : Candidates}

theorem single (hit : a.run p w = some (v,k)) :
    walk p [w] (.atom a) = some ([v],a.emit k) := by
  simp [walk,across,hit,guard]

def Plain : Action → Prop | .window .. => False | _ => True

theorem inferred (fit : Fits host f.env i) (adv : f.advance a.ops = some g)
    (plain : Plain a) (k : Option Key) :
    ∃ j r, Tracks .infer [i] (a.emit k) [j] r ∧ Fits host g.env j ∧
      Effect (actionSpan a) i j := by
  suffices base : ∃ j r, Tracks .infer [i] (a.emit none) [j] r ∧ Fits host g.env j ∧
      Effect (actionSpan a) i j by
    obtain ⟨j,r,ran,last,eff⟩ := base
    cases k with
    | none => exact ⟨_,_,ran,last,eff⟩
    | some x =>
      have req : Tracks .infer [i] (.stmt (.invoke x)) [i] ((Action.request x).emit none) :=
        ⟨.atom (.request x),rfl,single rfl⟩
      exact ⟨_,_,tracks_seq.mpr ⟨_,_,_,req,ran,rfl⟩,last,eff⟩
  have op (y : Instr) (h : f.advance [y] = some g) :
      ∃ j r, Tracks .infer [i] (.block [y]) [j] r ∧ Fits host g.env j ∧
        Effect (actionSpan (.op y)) i j := by
    have cov : covered host .infer (.op y) := by cases y <;> rfl
    obtain ⟨j,z,hit,last,_⟩ := sync fit cov h
    exact ⟨j,_,⟨.atom (.op y),rfl,single hit⟩,last,effect fit cov hit⟩
  cases a with
  | window => contradiction
  | op y => exact op y adv
  | element _ _ x s n => exact op (.create x s n) adv
  | request x =>
    have eq := Option.some.inj ((show f.advance [] = some f from Frame.advance_iff.mpr rfl).symm.trans adv)
    subst g
    exact ⟨i,_,⟨.atom (.request x),rfl,single rfl⟩,fit,.identity ..⟩
  | skip =>
    have eq := Option.some.inj ((show f.advance [] = some f from Frame.advance_iff.mpr rfl).symm.trans adv)
    subst g
    exact ⟨i,_,⟨.atom .skip,rfl,single rfl⟩,fit,.identity ..⟩

def Permit (host : List Key) (p : Policy) : Action → Prop
  | .op (.create x s _) => ∀ d, p.lookup x s = some d → d.release.all (host.contains ·)
  | a => covered host p a

def Linear (host : List Key) (p : Policy) : Tree → Prop
  | .atom a => Permit host p a
  | .seq l r => Linear host p l ∧ Linear host p r
  | _ => False

private theorem created {x s n} (fit : Fits host f.env w)
    (grant : Permit host p (.op (.create x s n))) (adv : f.advance [.create x s n] = some g)
    (hit : register w x s (p.lookup x s) = some (v,k)) :
    Fits host g.env v ∧ Effect {add := true} w v ∧ Good host f g ((Action.op (.create x s n)).emit k) := by
  obtain ⟨name,_,eq⟩ := create_step adv
  have eff := added hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,h,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,endpt⟩ := Option.bind_eq_some_iff.mp rest
  cases endpt
  refine ⟨?_,eff,block_iff.mpr adv,by simp [Action.emit,Piece.block,E.Capability.Code.needs],rfl⟩
  rw [eq]
  constructor
  · intro r m
    rcases List.mem_cons.mp m with rfl | old
    · exact ⟨by simp [put],grant d h⟩
    have ne : r.owner ≠ x := by
      intro e
      have live := (fit.rows r old).1
      rw [e,name] at live
      contradiction
    simpa [put,ne] using fit.rows r old
  · intro z u e
    unfold put at e
    split at e
    · subst z; exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨r,m,same⟩ := fit.names _ _ e
    exact ⟨r,List.mem_cons_of_mem _ m,same⟩

theorem straight (fit : Fits host f.env w) (aux : Fits host f.env i)
    (permit : Linear host p t) (typedStep : typed f g t) (ran : walk p [w] t = some (vs,q)) :
    ∃ v j r, vs = [v] ∧ Fits host g.env v ∧ Effect (span t) w v ∧ Good host f g q ∧
      Tracks .infer [i] q [j] r ∧ Fits host g.env j ∧ Effect (span t) i j := by
  induction t generalizing w i f g vs q with
  | atom a =>
    have plain : Plain a := by
      cases a <;> first | trivial | contradiction
    cases h : a.run p w with
    | none => simp [walk,across,h] at ran
    | some res =>
      obtain ⟨v,k⟩ := res
      cases (single h).symm.trans ran
      obtain ⟨j,r,second,last,eff⟩ := inferred aux typedStep plain k
      suffices post : Fits host g.env v ∧ Effect (actionSpan a) w v ∧ Good host f g (a.emit k) from
        ⟨v,j,r,rfl,post.1,post.2.1,post.2.2,second,last,eff⟩
      · by_cases cov : covered host p a = true
        · obtain ⟨_,_,one,after,key⟩ := atom_step fit cov typedStep
          cases one.symm.trans h
          exact ⟨after,effect fit cov one,emitted cov typedStep key⟩
        · cases a with
          | op y =>
            cases y with
            | create =>
              exact created fit permit typedStep h
            | _ => exact (cov permit).elim
          | _ => exact (cov permit).elim
  | seq l r ih jh =>
    obtain ⟨m,a,b⟩ := typedStep
    rw [walk] at ran
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,_,rfl,x,u,good,aux1,y,z⟩ := ih fit aux permit.1 a one
    obtain ⟨_,_,_,rfl,x',u',good',aux2,y',z'⟩ := jh x y permit.2 b two
    exact ⟨_,_,_,rfl,x',u.seq u',combined good good',tracks_seq.mpr ⟨_,_,_,aux1,aux2,rfl⟩,
      y',z.seq z'⟩
  | _ => contradiction

-- 窗口可以首次固定布局，但不能更换任何已固定的相邻块。
theorem pinned {s b live} (ok : Fits host f.env w) (hit : observe w s b live = some v) :
    Fits host f.env v := by
  have keep : ∀ x y, pin live x = some y → y.owner = x.owner ∧ y.slot = x.slot ∧ y.info = x.info := by
    intro x y h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  constructor
  · have rows := ok.rows
    obtain ⟨_,gate,pass⟩ := Option.bind_eq_some_iff.mp hit
    clear ok hit gate
    induction w generalizing v with
    | nil => cases pass; simp
    | cons a tail ih =>
      rw [List.mapM_cons] at pass
      obtain ⟨x,h,more⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨ys,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      intro r m
      rcases List.mem_cons.mp m with rfl | mem
      · obtain ⟨one,two,three⟩ := keep _ _ h
        rw [one,two,three]
        exact rows _ List.mem_cons_self
      exact ih (fun _ m => rows _ (List.mem_cons_of_mem _ m)) rest r mem
  · intro x u bound
    obtain ⟨a,m,eq⟩ := ok.names x u bound
    obtain ⟨r,mem,h⟩ := (observed hit).2 a m
    exact ⟨r,mem,(keep _ _ h).1.trans eq⟩

def Related (host : List Key) (p : Policy) (f : E.State) (x y : Piece) :=
  ∀ {w i : World}, Fits host f.env w → Fits host f.env i →
    (Pass host p f [w] [i] x ↔ Pass host p f [w] [i] y)

-- 固定前段只需验证两次遍历都交出单个候选及对应的 E 帧。
theorem same_prefix {x y a : Piece} (rest : Related host p g x y)
    (ok : ∀ {w i : World} {vs us q r}, Fits host f.env w → Fits host f.env i →
      Tracks p [w] a vs q → Tracks .infer [i] q us r →
      E.Member f q.code.resources g ∧
      ∃ v j, vs = [v] ∧ us = [j] ∧ Fits host g.env v ∧ Fits host g.env j) :
    Related host p f (a.seq x) (a.seq y) := by
  intro w i fit aux
  rw [pass_seq,pass_seq]
  constructor <;> rintro ⟨_,_,_,_,_,run,⟨_,m⟩,keys,again,h⟩
  all_goals
    obtain ⟨⟨_,e⟩,v,j,rfl,rfl,first,last⟩ := ok fit aux run again
    cases m.symm.trans e
    refine ⟨_,_,_,_,_,run,⟨_,m⟩,keys,again,?_⟩
    first | exact (rest first last).mp h | exact (rest first last).mpr h

theorem view {x y : Piece} (site : UnifiedViews.Plan) (rest : Related host p f x y) :
    Related host p f (site.piece.seq x) (site.piece.seq y) := by
  apply same_prefix rest
  rintro w i vs us q r fit aux ⟨_,h,run⟩ second
  cases h
  let live := site.last.slots.map fun s => (s,site.last.block s)
  let b := site.last.block site.slot
  change walk p [w] (.atom (.window site.slot b site.events live)) = _ at run
  cases first : observe w site.slot b live with
  | none => simp [walk,across,Action.run,first] at run
  | some v =>
    have step : (Action.window site.slot b site.events live).run p w = some (v,none) := by
      simp [Action.run,first]
    cases (single step).symm.trans run
    obtain ⟨_,h,again⟩ := second
    cases h
    cases nxt : observe i site.slot b live with
    | none => simp [walk,across,Action.run,nxt] at again
    | some j =>
      have h : (Action.window site.slot b site.events live).run .infer i = some (j,none) := by
        simp [Action.run,nxt]
      cases (single h).symm.trans again
      exact ⟨block_iff.mpr (Frame.advance_iff.mpr rfl),_,_,rfl,rfl,pinned fit first,pinned aux nxt⟩

def Licensed (host : List Key) (p : Policy) :=
  ∀ x s d, p.lookup x s = some d → d.release.all (host.contains ·) = true

theorem fixed_block {x y : Piece} {xs : List Instr} (all : Licensed host p)
    (adv : f.advance xs = some g) (rest : Related host p g x y) :
    Related host p f ((Piece.block xs).seq x) ((Piece.block xs).seq y) := by
  have permit (z : Instr) : Permit host p (.op z) := by
    cases z with
    | create x s n => exact all x s
    | _ => exact rfl
  have line : Linear host p (block xs) := by
    clear adv
    induction xs with
    | nil => exact rfl
    | cons a xs ih =>
      cases xs with
      | nil => exact permit _
      | cons => exact ⟨permit _,ih⟩
  apply same_prefix rest
  rintro w i vs us q r fit aux ⟨_,h,ran⟩ again
  cases h
  obtain ⟨v,j,_,rfl,last,_,good,second,final,_⟩ :=
    straight fit aux line (block_typed adv) ran
  exact ⟨good.member,v,j,rfl,(again.unique second).1,last,final⟩

end SHITalgebra.L1.Metadata.Static.Physical
