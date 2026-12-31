/-! 包解析的纯结果。文件加载和前端解析用同一次选择确定模块身份。 -/
namespace Accord.Package

/-- 入口包沿用空名字。别名表仅包含当前包直接声明的依赖。 -/
structure Scope where
  name : String := ""
  aliases : List (String × String) := []
  deriving BEq, Inhabited

structure Target where
  owner : String
  path : String

/-- 内部包名带有源码标识符不能使用的 @，不把机器上的绝对路径放进符号。 -/
def Target.key (t : Target) : String :=
  if t.owner.isEmpty then t.path else t.owner ++ "." ++ t.path

def Scope.resolve (scope : Scope) (path : String) : Target := Id.run do
  if !scope.aliases.isEmpty then
    if let alias :: rest := path.splitOn "." then
      if let some target := scope.aliases.lookup alias then
        return ⟨target, String.intercalate "." rest⟩
  return ⟨scope.name, path⟩

end Accord.Package
