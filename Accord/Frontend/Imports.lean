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
  expect ";"
  return (std,t)

/-- 从路径首词读到分号。保留原词元位置，供局部绑定和文件加载共同使用。 -/
def readPath (ts : Array Token) (start : Nat) : Except String (Bool × Token × Nat) := do
  let some firstToken := ts[start]? | throw "IMPORT: 缺少模块路径"
  -- 只有 import! 允许把标准库根本身绑定为名字。
  if firstToken.text == "std" && ts[start+1]?.any (·.text == ";") then
    return (true,{firstToken with text := ""},start+1)
  let ((std,t),rest) ← modulePath.run {ts, pos := start}
  return (std,t,rest.pos - 1)

-- 文件依赖发现与 L2 使用相同的语法入口。位置指向当前 let 的起点。
def binding? (ts : Array Token) (i : Nat) : Except String (Option (Bool × Token × Nat)) := do
  let word := fun (j : Nat) => (ts[j]?.map Token.text).getD ""
  if word i != "let" || !Parse.isName (word (i+1)) then return none
  let ann := word (i+2) == ":" && word (i+3) == "Module"
  let eq := if ann then i+4 else i+2
  if word eq != "=" || word (eq+1) != "import" || word (eq+2) != "!" then return none
  return some (← readPath ts (eq+3))

private def header : Parser (Array Token × Array Token) := do
  let mut locals := #[]
  let mut libs := #[]
  while ← accept "import" do
    let (std,t) ← modulePath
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
