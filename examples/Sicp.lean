import Accord.Interpreter

/- Accord 的 CLI 暂时没有字符串输入。这里仅把 ASCII 命令行参数装入 byte_at，
   然后将拼好的源码交给同一个检查和运行入口。Lisp 语法与求值全部在 .ac 中。 -/

private def inputFn (text : String) : String := Id.run do
  let mut buf := "fn byte_at = i: i32 -> i32 {\n"
  for c in text.toList, i in [:text.length] do
    buf := buf ++ "    if i == " ++ toString i ++ " { return " ++ toString c.toNat ++ "; }\n"
  return buf ++ "    0\n}\n"

def main (args : List String) : IO UInt32 := do
  let [stage,mode,text] := args | do
    IO.eprintln "lake env lean --run examples/Sicp.lean l1|l2 eval|meta '(+ 40 2)'"
    return 2
  unless ["l1","l2"].contains stage && ["eval","meta"].contains mode &&
      text.length ≤ 256 && text.toList.all (fun c => 0 < c.toNat && c.toNat < 128) do
    IO.eprintln "需要 l1 或 l2、eval 或 meta，以及至多 256 个非 NUL ASCII 字符"
    return 2
  let src ← IO.FS.readFile s!"examples/sicp-{stage}.ac"
  let reader ← IO.FS.readFile "examples/sicp-reader.ac.inc"
  let [before,rest] := src.splitOn "fn demo =" | throw (IO.userError "缺少 demo")
  let [_,entry] := rest.splitOn "fn main =" | throw (IO.userError "缺少 main")
  let call := if mode == "meta" then "meta p" else "eval p nil 1"
  let demo := "fn demo = () -> i32 { let p = read_program (); if p 1 == -104 { return -104; } " ++ call ++ " }\n"
  let program := before ++ inputFn text ++ reader ++ "\n" ++ demo ++ "fn main =" ++ entry
  match Accord.runSource program (limits := {steps := 1000000}) with
  | .error msg => IO.eprintln msg; return 1
  | .ok out =>
    if out.value < -100 then
      IO.eprintln s!"Lisp 返回非数字或错误，标记为 {out.value}"
      return 1
    IO.println out.value
    return 0
