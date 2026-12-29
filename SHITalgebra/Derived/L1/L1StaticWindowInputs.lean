import SHITalgebra.Derived.L1.L1StaticWindowRows

/-! 动态容器的局部槽清理后，两轮检查保留原有实例和显式取出的末元。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context Handler ByteTree)
open E.Capability (Key)
open Dispatch (Cases)

variable {host : List Key} {ds : List Decl} {fs : List Family} {p : Policy}
  {x y a q : Piece} {f g : E.State} {w i v j : World} {l : RecGrow.Layout}

theorem prepend (first : Tracks p [w] a [v] q) (good : Good host f g q)
    (second : Tracks .infer [i] q [j] y) :
    Pass host p f [w] [i] (a.seq x) ↔ Pass host p g [v] [j] x := by
  rw [pass_seq]
  constructor
  · rintro ⟨_,_,_,_,_,left,⟨_,mem⟩,_,right,h⟩
    obtain ⟨rfl,rfl⟩ := left.unique first
    obtain ⟨rfl,rfl⟩ := right.unique second
    obtain ⟨_,eq⟩ := good.member
    cases mem.symm.trans eq
    exact h
  · exact fun h => ⟨_,_,_,_,_,first,good.member,good.auth,second,h⟩

theorem session {xs : List Instr} (ok : ElementBlock xs)
    (permit : allowed host (resolve fs l.box l.base)) (adv : f.advance xs = some g)
    (fit : Fits host f.env w) (aux : Fits host f.env i) (ds : List Decl) :
    ∃ v j, Fits host g.env v ∧ Fits host g.env j ∧
      Effect {add := true,drop := true} w v ∧ Effect {add := true,drop := true} i j ∧
      Rows (.families ds fs) l w xs v ∧ Rows .infer l i xs j ∧
      ∀ x, Pass host (.families ds fs) f [w] [i] ((elements l xs).seq x) ↔
        Pass host (.families ds fs) g [v] [j] x := by
  have cov : supports host (.families ds fs) (elementOps l.box l.base xs) ∧
      Linear host (.families ds fs) (elementOps l.box l.base xs) ∧
      (span (elementOps l.box l.base xs)).valid = true ∧
      (span (elementOps l.box l.base xs)).needsSubset = false := by
    clear ok adv
    induction xs with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons a xs ih =>
      cases a <;> simp [elementOps,supports,Linear,Permit,elementAction,covered,
        Policy.elementInfo,permit,span,Span.seq,actionSpan,ih]
  obtain ⟨grant,line,valid,no⟩ := cov
  have ty := elements_typed l.box l.base adv
  obtain ⟨_,q,run,_⟩ := walked fit grant ty valid (by simp [no])
  obtain ⟨v,j,r,rfl,after,effect,good,again,last,effect'⟩ := straight fit aux line ty run
  have ord : (span (elementOps l.box l.base xs)).ordered = true := by
    rw [element_span]; exact ordered_block ok
  have weaker {u z} (h : Effect (span (elementOps l.box l.base xs)) u z) :
      Effect {add := true,drop := true} u z :=
    ⟨by intro bad; contradiction,by intro bad; contradiction,fun _ => h.stable ord⟩
  obtain ⟨first,second⟩ := rows_of_walk run again
  exact ⟨v,j,after,last,weaker effect,weaker effect',first,second,fun _ =>
    prepend (a := elements l xs) ⟨_,rfl,run⟩ good again⟩

variable {st : Creation.State} {ns : List Name} {use : RecUse.Body}

theorem container (ctx : Context st ns f) (ok : UnifiedContainer.Valid l st ns use)
    (permit : allowed host (resolve fs l.box l.base)) (xs : List Nat)
    (rest : ∀ g, Context (TakeLast.moved l st) (ns ++ [l.ret]) g →
      Related host (.families ds fs) g x y) :
    Related host (.families ds fs) f ((elements l (RecUse.code l xs use)).seq x)
      ((elements l (RecUse.code l [] use)).seq y) := by
  intro w i fit aux
  obtain ⟨g,after,h⟩ := UnifiedContainer.session ctx ok xs
  obtain ⟨u,erased,e⟩ := UnifiedContainer.session ctx ok []
  have eq : u = g := Frame.same_frame (erased.env.trans after.env.symm) (by simp)
  subst u
  have sub : SubLive g f := by
    intro s
    rw [ctx.table,after.table]
    exact id
  obtain ⟨v,j,l1,l2,a,b,_,_,left⟩ := session (session_block ..) permit h fit aux ds
  obtain ⟨v',j',r1,r2,c,d,_,_,right⟩ := session (session_block ..) permit e fit aux ds
  have same := a.agree c rfl fit l1 r1 (fun _ => sub)
  have same' := b.agree d rfl aux l2 r2 (fun _ => sub)
  subst v'
  subst j'
  rw [left,right]
  exact rest g after l1 l2

variable {s root : Slot}

private theorem take_agree {xs ys : List Nat} {n m : Nat} {info : Info}
    (ctx : Context st ns f) (ok : TakeLast.ReadyIn l s st ns)
    (after : Context (TakeLast.summary (UnifiedContainer.take l s) st root .ok)
      (TakeLast.exitNames l ns) g)
    (key : p.elementInfo l.box l.base l.box s = some info)
    (fit : Fits host f.env w) (lhs : Fits host g.env v) (rhs : Fits host g.env j)
    (a : Effect {add := true,drop := true} w v) (c : Effect {add := true,drop := true} w j)
    (one : Rows p l w (TakeLast.code (UnifiedContainer.take l s) (.last xs n)) v)
    (two : Rows p l w (TakeLast.code (UnifiedContainer.take l s) (.last ys m)) j) :
    j = v := by
  obtain ⟨_,rfl,first⟩ := one.taken ok.1.1 key
  obtain ⟨_,rfl,second⟩ := two.taken ok.1.1 key
  exact a.agree_added c rfl fit lhs rhs (by rw [ctx.table]; exact ok.2.2)
    (by rw [ctx.table,after.table]; rfl) first second

-- 只在同一出口内比较输入。成功保留一个新槽，空输入只交回根。
theorem taken (ctx : Context st ns f) (ok : TakeLast.ReadyIn l s st ns)
    (src : st.env l.box = some root) (permit : allowed host (resolve fs l.box l.base))
    (u z : TakeLast.Input) (tag : u.tag = z.tag)
    (rest : ∀ g, Context (TakeLast.summary (UnifiedContainer.take l s) st root u.tag)
      (TakeLast.exitNames l ns) g → Related host (.families ds fs) g x y) :
    Related host (.families ds fs) f
      ((elements l (TakeLast.code (UnifiedContainer.take l s) u)).seq x)
      ((elements l (TakeLast.code (UnifiedContainer.take l s) z)).seq y) := by
  intro w i fit aux
  obtain ⟨g,after,h⟩ := UnifiedContainer.taken ctx ok src u
  obtain ⟨g',other,e⟩ := UnifiedContainer.taken ctx ok src z
  rw [← tag] at other
  have eq : g' = g := Frame.same_frame (other.env.trans after.env.symm) (by simp)
  subst g'
  obtain ⟨v,j,l1,l2,a,b,fst,snd,left⟩ := session (take_block ..) permit h fit aux ds
  rw [left]
  cases u <;> cases z <;> try contradiction
  · rw [left]; exact rest g after l1 l2
  · obtain ⟨v',j',r1,r2,c,d,fst',snd',right⟩ := session (take_block ..) permit e fit aux ds
    cases key : resolve fs l.box l.base with
    | none => simp [key,allowed] at permit
    | some info =>
      have same := take_agree (p := .families ds fs) ctx ok after key fit l1 r1 a c fst fst'
      have same' := take_agree (p := .infer) (info := {}) ctx ok after rfl aux l2 r2 b d snd snd'
      subst v'
      subst j'
      rw [right]
      exact rest g after l1 l2

-- 固定后段可以有分支、循环与调用，擦除输入不会改动该段。
def fixed : Body → Bool
  | .leave _ => true
  | .step _ b | .direct _ b | .recursive _ b | .changeArgs _ b | .channel _ b
  | .view _ b | .lexical _ b => fixed b
  | .branch _ a b | .scope a b | .loop _ a b => fixed a && fixed b
  | .call _ a b c => fixed a && fixed b && fixed c
  | _ => false

theorem unchanged {b : Body} (h : fixed b) : b.eraseInputs = b := by
  induction b <;> simp_all [fixed,Body.eraseInputs]

def supportedPrefix (host : List Key) (fs : List Family) : Body → Bool
  | .step _ b | .view _ b => supportedPrefix host fs b
  | .container l _ _ b => allowed host (resolve fs l.box l.base) && supportedPrefix host fs b
  | .takeLast l _ _ a b => allowed host (resolve fs l.box l.base) &&
      (supportedPrefix host fs a && supportedPrefix host fs b)
  | .branch _ a b => supportedPrefix host fs a && supportedPrefix host fs b
  | b => fixed b

def ready (host : List Key) (ds : List Decl) (fs : List Family) (b : Body) :=
  fixed b || (ds.all fun d => d.info.release.all (host.contains ·)) && supportedPrefix host fs b

theorem ready_same (b : Body) : ready host ds fs b = ready host ds fs b.eraseInputs := by
  have same : fixed b = fixed b.eraseInputs ∧
      supportedPrefix host fs b = supportedPrefix host fs b.eraseInputs := by
    induction b <;> simp_all [supportedPrefix,Body.eraseInputs,fixed]
  rw [ready,ready,same.1,same.2]

variable {b : Body} {hs : Cases Handler}

def output (host : List Key) (hs : Cases Handler) (st : Creation.State)
    (ns : List Name) (b : Body) : Option Piece := do
  let edges ← emit host unrestricted st ns (Control.finish host hs) b
  edges ()

private theorem branch_output {test : Name} {l r : Body}
    (ok : output host hs st ns (.branch test l r) = some x) :
    (st.env test).isSome ∧ ∃ part,
      Loop.choose (output host hs st ns l) (output host hs st ns r) = some part ∧
      x = (Piece.block [.read test]).seq part := by
  obtain ⟨_,built,hit⟩ := Option.bind_eq_some_iff.mp ok
  rw [emit] at built
  split at built
  · rename_i gate
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨part,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨(Bool.and_eq_true_iff.mp gate).1,part,by simpa [output,left,right] using found,rfl⟩
  · contradiction

theorem branch_related {l r l' r' : Option Piece}
    (ls : Option.Rel (Related host p f) l l') (rs : Option.Rel (Related host p f) r r')
    (one : Loop.choose l r = some x) (two : Loop.choose l' r' = some y) :
    Related host p f x y := by
  cases ls <;> cases rs <;> cases one <;> cases two
  case some.some =>
    rename_i left _ _ right
    intro w i fit aux
    rw [pass_branch,pass_branch,left fit aux,right fit aux]
  all_goals assumption

private theorem arm {p : Policy}
    (h : ∀ {u v}, output host hs st ns b = some u → output host hs st ns b.eraseInputs = some v →
      Related host p f u v) :
    Option.Rel (Related host p f) (output host hs st ns b) (output host hs st ns b.eraseInputs) := by
  have rel : Option.Rel Corresponds (output host hs st ns b) (output host hs st ns b.eraseInputs) :=
    input_shape_at host hs st ns b
  generalize output host hs st ns b = u, output host hs st ns b.eraseInputs = v at *
  cases rel with
  | none => exact .none
  | some => exact .some (h rfl rfl)

private def take_arm (host : List Key) (hs : Cases Handler) (st : Creation.State)
    (ns : List Name) (l : RecGrow.Layout) (s root : Slot) (u : TakeLast.Input) (b : Body) :=
  let t := UnifiedContainer.take l s
  (output host hs (TakeLast.summary t st root u.tag) (TakeLast.exitNames l ns) b).map
    (elements l (TakeLast.code t u)).seq

private theorem take_output {u : TakeLast.Input} {yes no : Body}
    (hit : output host hs st ns (.takeLast l s u yes no) = some x) :
    TakeLast.ReadyIn l s st ns ∧ ∃ root, st.env l.box = some root ∧
      Loop.choose (take_arm host hs st ns l s root (UnifiedContainer.success u) yes)
        (take_arm host hs st ns l s root .empty no) = some x := by
  obtain ⟨_,built,result⟩ := Option.bind_eq_some_iff.mp hit
  rw [emit] at built
  split at built
  · rename_i gate
    obtain ⟨_,src,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    refine ⟨gate.2,_,src,?_⟩
    simp only [take_arm,UnifiedContainer.success_tag]
    simpa [output,TakeLast.Input.tag,left,right,before] using result
  · contradiction

private theorem take_related {u z : TakeLast.Input}
    (ctx : Context st ns f) (ok : TakeLast.ReadyIn l s st ns)
    (src : st.env l.box = some root) (permit : allowed host (resolve fs l.box l.base))
    (tag : u.tag = z.tag)
    (rest : ∀ {g x y}, Context (TakeLast.summary (UnifiedContainer.take l s) st root u.tag)
      (TakeLast.exitNames l ns) g →
      output host hs (TakeLast.summary (UnifiedContainer.take l s) st root u.tag)
        (TakeLast.exitNames l ns) b = some x →
      output host hs (TakeLast.summary (UnifiedContainer.take l s) st root u.tag)
        (TakeLast.exitNames l ns) b.eraseInputs = some y →
      Related host (.families ds fs) g x y) :
    Option.Rel (Related host (.families ds fs) f)
      (take_arm host hs st ns l s root u b) (take_arm host hs st ns l s root z b.eraseInputs) := by
  let out := TakeLast.summary (UnifiedContainer.take l s) st root u.tag
  let names := TakeLast.exitNames l ns
  have rel : Option.Rel Corresponds (output host hs out names b)
      (output host hs out names b.eraseInputs) := input_shape_at host hs out names b
  simp only [take_arm,← tag]
  generalize hx : output host hs out names b = x, hy : output host hs out names b.eraseInputs = y at rel ⊢
  cases rel with
  | none => exact .none
  | some => exact .some (taken ctx ok src permit u z tag fun _ after => rest after hx hy)

private theorem paths (ctx : Context st ns f) (lic : Licensed host (.families ds fs))
    (ok : supportedPrefix host fs b) (one : output host hs st ns b = some x)
    (two : output host hs st ns b.eraseInputs = some y) :
    Related host (.families ds fs) f x y := by
  induction b generalizing st ns f x y with
  | step es b ih =>
    rw [Body.eraseInputs] at two
    obtain ⟨_,built,hit⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,other,hit'⟩ := Option.bind_eq_some_iff.mp two
    rw [emit] at built other
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,other⟩ := Option.bind_eq_some_iff.mp other
    obtain ⟨_,scan,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,scan',other⟩ := Option.bind_eq_some_iff.mp other
    cases scan.symm.trans scan'
    obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,next,eq'⟩ := Option.bind_eq_some_iff.mp other
    cases eq; cases eq'
    obtain ⟨_,lft,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨_,rgt,rfl⟩ := Option.map_eq_some_iff.mp hit'
    obtain ⟨g,after,step⟩ := Unwind.enter ctx scan
    exact fixed_block lic step (ih after ok (by simp [output,pass,lft]) (by simp [output,next,rgt]))
  | view site b ih =>
    rw [Body.eraseInputs] at two
    obtain ⟨_,built,hit⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,other,hit'⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨q,_,_,ran,_,next,found,rfl,_⟩ := view_exit ctx built hit
    obtain ⟨_,_,_,ran',_,next',found',rfl,_⟩ := view_exit ctx other hit'
    cases ran.symm.trans ran'
    exact view q (ih ctx ok (by simp [output,next,found]) (by simp [output,next',found']))
  | container l xs use b ih =>
    obtain ⟨grant,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [Body.eraseInputs] at two
    unfold output at one two
    rw [emit] at one two
    split at one
    · rename_i gate
      rw [ite_eq_left gate] at two
      obtain ⟨_,built,hit⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨_,other,hit'⟩ := Option.bind_eq_some_iff.mp two
      obtain ⟨_,a,eq⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,c,eq'⟩ := Option.bind_eq_some_iff.mp other
      cases eq; cases eq'
      obtain ⟨_,lft,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨_,rgt,rfl⟩ := Option.map_eq_some_iff.mp hit'
      exact container ctx gate.2 grant xs fun g after =>
        ih after tail (by simp [output,a,lft]) (by simp [output,c,rgt])
    · contradiction
  | takeLast l s u yes no ih jh =>
    obtain ⟨grant,arms⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp arms
    rw [Body.eraseInputs] at two
    obtain ⟨valid,_,src,a⟩ := take_output one
    obtain ⟨_,_,src',c⟩ := take_output two
    cases src.symm.trans src'
    refine branch_related ?_ ?_ a c
    · apply take_related ctx valid src grant (UnifiedContainer.success_tag u)
      exact fun after => ih after left
    · apply take_related ctx valid src grant rfl
      exact fun after => jh after right
  | branch test l r ih jh =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [Body.eraseInputs] at two
    obtain ⟨hit,_,a,rfl⟩ := branch_output one
    obtain ⟨_,_,c,rfl⟩ := branch_output two
    exact fixed_block lic (Unwind.read_step ctx hit)
      (branch_related (arm (ih ctx left)) (arm (jh ctx right)) a c)
  | _ =>
    rw [unchanged (by exact ok),one] at two
    cases two
    exact fun _ _ => Iff.rfl

theorem audit_same (ok : ready host ds fs b)
    (one : Unified.lower host hs b = some x)
    (two : Unified.lower host hs b.eraseInputs = some y) :
    audit host (.families ds fs) x = audit host (.families ds fs) y := by
  simp only [ready,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with h | ⟨all,path⟩
  · rw [unchanged h,one] at two
    cases two
    rfl
  have lic : Licensed host (.families ds fs) := by
    intro n s d hit
    simp only [Policy.lookup] at hit
    split at hit
    · rename_i eq
      cases hit
      exact List.all_eq_true.mp all _ (List.mem_filter.mp
        (by rw [eq]; exact List.mem_cons_self)).1
    · contradiction
  exact Bool.eq_iff_iff.mpr (by
    rw [audited,audited]
    exact paths (hs := hs) Unwind.start lic path one two (start host) (start host))

theorem windows_same (rel : Corresponds a q) : hasWindow a.bytes = hasWindow q.bytes := by
  induction rel <;> simp_all [Piece.seq,Piece.branch,Piece.repeatBody,hasWindow,elements,Piece.block]

private theorem retained {bytes : ByteTree} {c : E.Capability.Code} {t : Tree} {us vs : Candidates}
    (parsed : parse bytes c = some t) (built : Certified p us t vs q)
    (window : hasWindow bytes) : hasWindow q.bytes := by
  induction bytes generalizing t c us vs q with
  | empty | elements => contradiction
  | window =>
    cases c <;> try contradiction
    rename_i prog
    cases prog <;> try contradiction
    rename_i ops
    cases ops <;> try contradiction
    cases parsed
    cases built
    rename_i k _
    cases k <;> rfl
  | seq _ _ ih jh | branch _ _ ih jh =>
    cases c <;> try contradiction
    case resource prog => cases prog <;> contradiction
    all_goals
      obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      cases built
      rename_i first second
      simp only [Piece.seq,Piece.branch,hasWindow,Bool.or_eq_true] at window ⊢
      exact window.imp (ih l first) (jh r second)
  | loop _ ih =>
    cases c <;> try contradiction
    case resource prog => cases prog <;> contradiction
    all_goals
      obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp parsed
      cases eq
      cases built with
      | loop _ inner _ => have kept := ih h inner window; exact kept

theorem audit_exact (auth : authorized host fs b)
    (base : Unified.lower host hs b = some x) (hit : hasWindow x.bytes) :
    (Fragment.lower host hs (.dynamic ds fs b)).isSome = audit host (.families ds fs) x := by
  simp only [Fragment.lower,Fragment.base,auth,base,guard,audit]
  cases step : attachPolicy host (.families ds fs) x with
  | none => simp [step]
  | some r =>
    obtain ⟨_,q,added,_,bytes⟩ := attachedPolicy step
    obtain ⟨t,_,parsed,built,_⟩ := assembled added
    have win : hasWindow r.bytes := bytes.symm ▸ retained parsed built hit
    cases eq : assemble .infer r <;> simp [consistent,win,eq,step]

end SHITalgebra.L1.Metadata.Static.Physical
