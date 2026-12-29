import Accord.Interpreter

/-! 编译期检查字节界限与字段封装。原生字节结果及堆失败见 CheckC11。 -/
open Accord

private def reject (src why : String) (target : IntTarget := {}) : IO Unit := do
  match checkSource src target with
  | .error e => unless e.contains why do throw (IO.userError s!"expected {why}, got {e}")
  | .ok _ => throw (IO.userError s!"missing {why}")

def main : IO Unit := do
  reject "fn main = () -> i32 { let a = \"\\x\"; 0 }" "STRING_ESCAPE"
  reject "fn main = () -> i32 { let a = \"// }" "STRING:"
  reject "fn main = () -> i32 { let n = str.len \"x\"; 0 }" "IMPORT"
  reject "import std.text.str; fn main = () -> i32 { str.len 0; 0 }" "TYPE"
  reject "import std.text.str; fn main = () -> i32 { let x = str_byte_at \"\" 0; 0 }" "PRIVATE"
  reject "import std.text.string; fn bad = v: Vec u8 -> String { String v } fn main = () -> i32 { 0 }" "STRING_PRIVATE"
  reject "import std.text.string; fn bad = s: ref String -> usize { vec.len s.bytes } fn main = () -> i32 { 0 }" "STRING_PRIVATE"
  let target : IntTarget := {wordSize := .bits16}
  let program := fun s => "import std.text.str; fn main = () -> i32 { let n = str.len \"" ++ s ++ "\"; 0 }"
  let max := String.ofList (List.replicate 21845 '猫')
  let _ ← IO.ofExcept (checkSource (program max) target)
  reject (program (max ++ "a")) "STRING_SIZE" target
  IO.println "Str UTF-8 limits and malformed literals, private storage and raw byte access OK"
