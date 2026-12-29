import Accord.Frontend.Parser

/-! 文件读取与纯编译共用导入语法。路径只由标识符组成。 -/
namespace Accord.Imports
open Parse

private def modulePath : Parser (Bool × Token) := do
  let std ← accept "std"
  if std then expect "."
  let mut t ← name
  while ← accept "." do
    let child ← name
    t := {t with text := t.text ++ "." ++ child.text}
  return (std,t)

-- import!(std) 可以把标准库根本身绑定为名字。普通导入仍要求完整路径。
private def moduleArgument : Parser (Bool × Token) := do
  expect "("
  let path ← if (← peek).text == "std" && (← peek 1).text == ")" then do
      let t ← next
      pure (true,{t with text := ""})
    else modulePath
  expect ")"
  expect ";"
  return path

-- 文件依赖发现与 L2 使用相同的语法入口。位置指向当前 let 的起点。
def binding? (ts : Array Token) (i : Nat) : Except String (Option (Bool × Token × Nat)) := do
  let word := fun (j : Nat) => (ts[j]?.map Token.text).getD ""
  if word i != "let" || !Parse.isName (word (i+1)) then return none
  let ann := word (i+2) == ":" && word (i+3) == "Module"
  let eq := if ann then i+4 else i+2
  if word eq != "=" || word (eq+1) != "import" || word (eq+2) != "!" then return none
  let ((std,t),rest) ← moduleArgument.run {ts, pos := eq+3}
  return some (std,t,rest.pos - 1)

private def header : Parser (Array Token × Array Token) := do
  let mut locals := #[]
  let mut libs := #[]
  while ← accept "import" do
    let (std,t) ← modulePath
    expect ";"
    if std then
      if libs.any (fun (k : Token) => k.text == t.text) then
        throw (t.error s!"IMPORT: 重复导入 std.{t.text}")
      libs := libs.push t
    else
      if locals.any (fun (k : Token) => k.text == t.text) then
        throw (t.error s!"IMPORT: 重复导入 {t.text}")
      locals := locals.push t
  return (locals,libs)

def split (ts : Array Token) : Except String (Array Token × Array Token × Array Token) := do
  if !ts[0]?.any (·.text == "import") then return (#[],#[],ts)
  let ((locals,libs),rest) ← header.run {ts}
  return (locals,libs,ts.extract rest.pos ts.size)

end Accord.Imports
