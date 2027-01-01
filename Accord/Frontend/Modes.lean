import Accord.Frontend.Parser

/-! 源码形参采用声明的契约。对内部生成的环境形参传播权限，直到递归组不再改变。 -/
namespace Accord

abbrev Modes := List (String × List Passing)

def Func.resource (f : Func) := f.outputs.isSome || f.result.resource || f.params.any (·.2.resource)
def Func.direct (f : Func) (m : Modes) :=
  f.intents.any (·.2 == .readOnly) || f.total || !f.clauses.isEmpty || f.ffi.isSome || !f.widths.isEmpty || f.resource || ((m.lookup f.name.text).getD []).contains .update

namespace Modes

-- 仅跟踪当前词法环境中仍能看见的形参。对同一形参，移交比写回要求更强。
private structure Scan where
  names : List (String × Nat)
  modes : Array Passing
  calls : Modes
  locals : List String

private def mark (s : Scan) (t : Token) (take : Bool) : Scan := Id.run do
  let some i := s.names.lookup t.text | return s
  let current := s.modes[i]!
  let next := if !current.heap then Passing.update
    else if take || current == .taken then .taken else .owned
  return {s with modes := s.modes.set! i next}

private def transfer (s : Scan) (e : Expr) (target : Option String := none) : Scan := Id.run do
  let .var t := e | return s
  let some i := s.names.lookup t.text | return s
  if !s.modes[i]!.heap then return s
  return mark s t (target != some t.text)

private partial def callsIn (s : Scan) (e : Expr) (targets : List String := []) : Scan := Id.run do
  match e with
  | .alloc _ init => return callsIn s init
  | .binary _ a b => return callsIn (callsIn s a) b
  | .call t args =>
    let mut out := s
    for arg in args do out := callsIn out arg
    if s.locals.contains t.text then return out
    if let some ps := s.calls.lookup t.text then
      for p in ps, arg in args do
        if let .var x := arg then
          if p.exclusive then out := mark out x (p == .taken && !targets.contains x.text)
    else if t.text == "#element_set" || t.text == "#element_swap_last" then
      if let .var buffer :: _ := args.toList then out := mark out buffer false
    else if t.text == "#element_relocate" then
      if let [.var src,.var dst] := args.toList then out := mark (mark out src false) dst false
    else if t.text == "#element_append" || t.text == "#element_take" then
      if let .var buffer :: rest := args.toList then
        out := mark out buffer false
        if t.text == "#element_append" then
          if let [.var x] := rest then out := transfer out (.var x)
    else if t.text == "#slice" then
      if let [.var backing, _, _] := args.toList then out := mark out backing false
    else if t.text == "init_buffer" then
      if let [.var block, _] := args.toList then out := mark out block true
    else if let some (x,rhs) := e.exchange? (fun _ => true) then
      -- 前面的 locals 与 calls 已排除同名的局部值、构造器和函数。
      out := transfer (mark out x false) rhs
    return out
  | _ => return s

private def hide (s : Scan) (t : Token) : Scan :=
  {s with names := s.names.filter (·.1 != t.text), locals := t.text :: s.locals}

private partial def block (start : Scan) (stmts : Array Stmt) : Scan := Id.run do
  let mut s := start
  for st in stmts do
    match st with
    | .bind t _ rhs | .bindMatch _ t _ rhs => s := hide (transfer (callsIn s rhs) rhs) t
    | .assign t rhs => s := transfer (callsIn (mark s t false) rhs [t.text]) rhs (some t.text)
    | .write t rhs => s := callsIn (mark s t false) rhs
    | .ret _ e => s := transfer (callsIn s e) e
    | .discard _ e => s := callsIn s e
    | .scatter t args _ fill => s := callsIn s (.call t args) (fill.map (·.text))
    | .seal _ storage _ fields =>
      if let some x := storage then s := mark s x true
      for (x,ty) in fields do
        if ty.resource then s := mark s x true
    | .openCell x .. => s := mark s x true
    | .mark x true => s := mark s x true
    | .ports xs false =>
      for x in xs do s := mark s x true
    | .gather .. | .jump _ | .unpack .. | .cases .. | .mark .. | .ports .. | .inactive .. | .vacant .. => pure ()
    | .scope p body => if p.text != "#type_of" then s := block s body
    | .branch _ test a b => s := block (block (callsIn s test) a) b
    | .loop _ test body => s := block (callsIn s test) body
    | .attempt _ init t a b =>
      let u := callsIn s init
      s := block {u with modes := (block (hide u t) a).modes} b
  return {start with modes := s.modes}

-- 复用同一遍权限扫描判断已展开的模式绑定是否被接管。
def takes (calls : Modes) (xs : List Token) (body : Array Stmt) : Bool :=
  let names := xs.zipIdx.map fun (x,i) => (x.text,i)
  let s : Scan := ⟨names,Array.replicate xs.length .shared,calls,[]⟩
  (block s body).modes.contains .taken

-- x 是声明权限的形参，ty 是当前实际传递的叶子类型。
def declared (f : Func) (x : Token) (ty : Ty) (fallback : Passing) : Passing :=
  match f.intents.lookup x.text with
  | some .byValue => if ty.resource then .taken else .value
  | some .readOnly => if ty.resource then .shared else .value
  | some .writeback => if ty.resource then .owned else .update
  | none => fallback

-- 只有内部回调的环境形参需要推导。源码形参的行为固定，不随实现改变。
def infer (fs : Module) : Modes := Id.run do
  let constructors := fs.records.toList.map (·.name.text)
  let mut modes : Modes := fs.funcs.toList.map fun f =>
    (f.name.text, f.params.toList.map fun (x,ty) => declared f x ty (if ty.resource then .shared else .value))
  -- 每个参数至多升级两次。后续降级还要逐个出口验证推导的契约。
  for _ in [:(fs.funcs.foldl (fun n f => n + 2 * f.params.size) 1)] do
    let next := fs.funcs.toList.map fun f =>
      let names := f.params.toList.zipIdx.map fun ((t,_),i) => (t.text,i)
      let ps := ((modes.lookup f.name.text).getD []).toArray
      let s : Scan := ⟨names,ps,modes,names.map Prod.fst ++ constructors⟩
      let ms := match f.ffi with
        | some spec => if spec.callback then (block s f.body).modes.toList else spec.modes
        | none =>
          let scanned := (block s f.body).modes
          f.params.toList.zipIdx.map fun ((x,ty),i) => declared f x ty scanned[i]!
      (f.name.text,ms)
    if next == modes then break
    modes := next
  return modes

end Modes
end Accord
