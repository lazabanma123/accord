import Accord.Interpreter

/-! 反射视图交给普通方法查找。测试局部名、作用域、字段表达式、控制流和 L2 预算。 -/
open Accord

private def inspectType := "import std.lang.reflect;
struct Row { a: i32, b: i32 }
interface Tag { fn tag: Self -> i32; }
impl Tag for Row { fn tag = row: Row -> i32 { row.a } }
fn inspect = T: Type -> Decl {
    let view = fields_of(T);
    let index = 0;
    for field in view {
        let view = methods_of(T);
        for method in view {
            if same_interface(method.owner, Tag) { index = index + 20; }
        }
    }
    for field in (view) {
        index = index + 1;
        continue;
    }
    if index == 42 { return quote { fn answer = () -> i32 { 42 } }; }
    reflect_error()
}
inspect!(Row);
fn main = () -> i32 { answer() }"

-- 两个声明、一个形参、两条返回语句和两个非调用表达式。第二个函数的形参视图为空。
private def inspectBody := "import std.lang.reflect;
fn inspect = source: Decls -> Decls {
    let out = quote {};
    let score = 0;
    let decls = declarations_of(source);
    for d in decls {
        match d {
            Function(f) => {
                score = score + 10;
                let params = parameters_of(f.raw);
                for p in params {
                    if syntax_is(p.ty, quote { i32 }) { score = score + 10; }
                }
                let stmts = statements_of(f.body);
                for s in stmts {
                    if s.returns { score = score + 5; }
                    for e in s.steps {
                        if e.call { continue; }
                        score = score + 1;
                    }
                }
                let raw = f.raw;
                out = quote { #out #raw };
            }
            Other(_) => { return reflect_error(); }
        }
    }
    if score == 42 { return out; }
    reflect_error()
}
inspect!();
fn id = n: i32 -> i32 { n }
fn main = () -> i32 { id(42) }"

private def accept (src : String) : IO Unit := do
  let program ← IO.ofExcept (checkProgram src)
  let out ← IO.ofExcept program.run
  unless out.value == 42 do throw (IO.userError s!"预期 42，得到 {out.value}")
  if program.code.items.any (·.name.contains "view_at") then
    throw (IO.userError "L2 遍历方法泄漏到 L1")

private def reject (src why : String) (limits : Stage.Limits := {}) : IO Unit := do
  match checkSource src (limits := limits) with
  | .ok _ => throw (IO.userError s!"预期拒绝 {why}")
  | .error err => unless err.contains why do throw (IO.userError s!"预期 {why}，得到 {err}")

def main : IO Unit := do
  accept inspectType
  accept inspectBody
  accept (inspectBody.replace "s.steps" "expressions_of(s)")
  accept (inspectBody.replace "for e in s.steps" "let exprs = s.steps; for e in exprs")
  -- quote 的内容留给生成物处理。即使含残缺的 for，未插入生成物时也不解析为循环。
  accept (inspectType.replace "let index = 0;" "let unused = quote { for bad in {} }; let index = 0;")
  reject (inspectType.replace "let view = fields_of(T);" "let view = 0;") "view_at"
  reject (inspectType.replace "let view = fields_of(T);" "let view = 0; { let view = fields_of(T); }") "view_at"
  reject (inspectType.replace "for field in view" "for field in") "REFLECT"
  reject inspectType "LIMIT" {steps := 1}
  reject inspectBody "LIMIT" {tokens := 4}
  IO.println "L2 反射遍历的六种接收者、作用域、quote 和预算均通过"
