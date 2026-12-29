import SHITalgebra.Core.Control.Structured

/-! 消除遮蔽后的直线分支。输入不含 free，退出时由作用域生成清理。
正常出口只离开当前分支。返回出口先交接结果，再清理本层与沿途的外层。 -/
namespace SHITalgebra.Owner.Scoped
open Structured (E)

def allowed (body : List Instr) : Bool :=
  body.all fun | .free _ => false | _ => true

def fall (env : Env) (body : List Instr) : Option (List Instr) :=
  if allowed body then block env body else none

def give (env : Env) (body : List Instr) (outer : List Name) (src ret : Name) :
    Option (List Instr) :=
  if allowed body then Target.leaveTo [] outer ret env body (bindings body) (.caller src)
  else none

variable {aliases : List Alias} {f m : Frame aliases} {body : List Instr}
  {h : Heap} {src ret : Name} {s : Slot} {outer : List Name}

-- 出口的清理名单来自本臂新建及移入的名字。其余绑定以块尾为准。
theorem fall_sound (wf : NoFuture h) (entry : project h = f.table)
    (user : allowed body = true) (pass : f.advance body = some m) :
    ∃ code before out last, fall f.env body = some code ∧
      (∀ r, E f (.block code .next) out r) ∧
      evalWith Heap.step f.env h body = some (m.env,before) ∧
      evalWith Heap.step f.env h code = some (out.env,last) ∧ project last = out.table ∧
      Exit (bindings body) m.env before out.env last := by
  have typed := Frame.advance_iff.mp pass
  rw [← entry] at typed
  obtain ⟨code,before,e,last,gen,ran,full,done,spec,_⟩ :=
    scope_sound (bindings body) wf (entry.symm ▸ f.owns) typed
  rw [entry] at full
  obtain ⟨out,ok,names,table⟩ := Frame.advance_of_eval (f := f) full
  exact ⟨code,before,out,last,by simpa [fall,user,block] using gen,
    fun _ => .next ok,ran,by rw [names,done],table.symm,by rw [names]; exact spec⟩

theorem give_sound (wf : NoFuture h) (entry : project h = f.table)
    (user : allowed body = true) (pass : f.advance body = some m)
    (bound : m.env src = some s) (fresh : m.env ret = none)
    (outside : ret ∉ bindings body ++ outer) :
    ∃ code before out last, give f.env body outer src ret = some code ∧
      (∀ g, E f (.block code .caller) g out) ∧
      evalWith Heap.step f.env h body = some (m.env,before) ∧
      evalWith Heap.step f.env h code = some (out.env,last) ∧ project last = out.table ∧
      out.env ret = some s ∧ out.env src = none ∧
      last.data s = before.data s ∧ last.epoch s = before.epoch s ∧
      Exit (bindings body ++ outer) (transfer m.env src ret) before out.env last := by
  have typed := Frame.advance_iff.mp pass
  rw [← entry] at typed
  obtain ⟨owns,before,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ f.owns) typed
  obtain ⟨tail,e,last,gen,done,keep,old,data,epoch,spec,_⟩ :=
    Target.kept_result safe (proj.symm ▸ owns) bound fresh outside
  have full : evalWith Heap.step f.env h (body ++ tail) = some (e,last) := by
    rw [eval_append,ran]
    exact done
  have check := eval_project wf full
  rw [entry] at check
  obtain ⟨out,ok,names,table⟩ := Frame.advance_of_eval (f := f) check
  refine ⟨body ++ tail,before,out,last,?_,fun _ => .caller ok,ran,?_⟩
  · unfold evalWith at typed
    obtain ⟨⟨_,ops⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [give,user,Target.leaveTo,lo,gen]
  · rw [names]
    exact ⟨full,table.symm,keep,old,data,epoch,spec⟩

-- 两个独立的局部块可以采用不同的名字、槽和操作。无需作者写清理。
private theorem local_block (user : allowed body = true) (ok : check body = true) :
    ∃ code, fall empty body = some code ∧ Frame.start.advance code = some Frame.start := by
  obtain ⟨code,_,gen,_,ran,_⟩ := block_closed ok
  exact ⟨code,by simp [fall,user,gen],Frame.start_iff.mpr ⟨_,ran⟩⟩

theorem local_if {yes no : List Instr} (left : allowed yes = true) (right : allowed no = true)
    (a : check yes = true) (b : check no = true) :
    ∃ x y, fall empty yes = some x ∧ fall empty no = some y ∧
      E Frame.start (.branch (.block x .next) (.block y .next)) Frame.start Frame.start := by
  obtain ⟨x,gx,hx⟩ := local_block left a
  obtain ⟨y,gy,hy⟩ := local_block right b
  exact ⟨x,y,gx,gy,.branch (.next hx) (.next hy)⟩

end SHITalgebra.Owner.Scoped
