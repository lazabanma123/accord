import Std

/-! 从文件入口检查普通库与调用方的权限。正常调用和错误程序都交给实际 CLI。 -/
open System

private def run (file : FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / (if Platform.isWindows then "accord.exe" else "accord")).toString
    args := args.push file.toString
  }

private def accept (file : FilePath) (src : String) : IO Unit := do
  IO.FS.writeFile file src
  for (args,want) in [(#["--check"],"OK"),(#[],"42"),(#["--native"],"42")] do
    let r ← run file args
    unless r.exitCode == 0 && r.stdout.trimAscii.toString == want do
      throw (IO.userError s!"{src}: {args} {r.exitCode} {r.stdout} {r.stderr}")

private def reject (file : FilePath) (src : String) (reason := "PRIVATE") : IO Unit := do
  IO.FS.writeFile file src
  for flag in ["--check","--emit-c"] do
    let r ← run file #[flag]
    unless r.exitCode == 1 && r.stdout.isEmpty && r.stderr.contains (reason ++ ":") do
      throw (IO.userError s!"{src}: {flag} 预期 {reason}，实际 {r.exitCode} {r.stdout.take 60} {r.stderr}")

private def vault := "
    pub opaque struct Block { address: i32 }
    pub fn make = n: i32 -> Block { let b = Block(n); b }
    pub fn inspect = b: ref Block -> i32 { b.address }
    pub fn duplicate = b: Block -> Block { let c = clone(b); c }
    pub fn take = b: Block -> i32 { let Block(n) = b; n }
"

def main : IO Unit := IO.FS.withTempDir fun root => do
  let dir := root / "src"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "vault.ac") vault
  let file := dir / "main.ac"
  let api := "import vault;
    pub fn pass = x: Block -> Block { x }
    fn main = () -> i32 {
        let b = make(42);
        let n = inspect(b);
        let c = pass(b);
        let d = duplicate(c);
        if n != 42 { return 0; }
        take(d)
    }"
  accept file api
  let out ← run file #["--api"]
  unless out.exitCode == 0 && out.stdout.contains "opaque struct Block" && !out.stdout.contains "address" do
    throw (IO.userError s!"公开摘要泄露表示或缺少声明 {out.stdout} {out.stderr}")
  accept file "let v = import!(vault);
    fn main = () -> i32 { let b = v.make(42); v.take(b) }"
  for code in ["let second = Block(42);", "let x = h.address;", "h.address = 2;",
      "let Block(n) = h;", "let b = clone(h);", "let w = Wrapper(h); let b = clone(w);",
      "let q: Option(Block) = Some(h); let b = clone(q);"] do
    reject file ("import vault; import std.core.option; struct Wrapper { value: Block }
      fn main = () -> i32 { let h = make(1); " ++ code ++ " 0 }")
  reject file "let v = import!(vault); let B = v.Block;
    fn main = () -> i32 { let h = B(42); 0 }"
  reject file "import vault; impl Copy for Block {} fn main = () -> i32 { 0 }"
  reject file "pub opaque struct Secret { n: Owned(i32) } impl Copy for Secret {} fn main = () -> i32 { 0 }" "COPY"
  IO.FS.writeFile (dir / "key.ac") "
    pub opaque struct Key { number: i32 }
    impl Copy for Key {}
    pub fn issue = n: i32 -> Key { Key(n) }
    pub fn code = k: Key -> i32 { k.number }"
  accept file "import key; fn main = () -> i32 { let k = issue(21); code(k) + code(k) }"
  accept file "let m = import!(key); fn main = () -> i32 { let k = m.issue(21); m.code(k) + m.code(k) }"
  for expr in ["Key(42)", "k.number", "k.number = 0; 42"] do
    reject file ("import key; fn main = () -> i32 { let k = issue(42); " ++ expr ++ " }")
  reject file "import key; struct Envelope { k: Key }
    fn main = () -> i32 { let x = Envelope(issue(42)); x.k.number = 0; 42 }"
  reject file "import key; import std.core.option;
    fn main = () -> i32 { let a: Option(Key) = Some(issue(42));
      match a { Some(k) => { k.number = 0; } None => {} } 42 }"
  -- 解构要求 Move，在读取字段之前已经被拒绝。
  reject file "import key; fn main = () -> i32 { let k = issue(42); let Key(n) = k; n }" "TYPE"
  reject file "let m = import!(key); fn main = () -> i32 { let k = m.issue(42); k.number }"
  reject file "import vault; fn main = () -> i32 { let b = make(42); let z = take(b); inspect(b) }" "MOVED"
  IO.FS.writeFile (dir / "wrap.ac") "
    struct Inner { secret: i32 }
    pub opaque struct Ticket(T) { data: Inner, label: T }
    pub fn ticket = v: i32 -> Ticket(i32) { let a = Inner(v); let b: Ticket(i32) = Ticket(a, v); b }
    pub fn readLabel = t: ref (Ticket(i32)) -> i32 { t.label }"
  accept file "import wrap; fn main = () -> i32 { let a = ticket(42); readLabel(a) }"
  reject file "import wrap; fn main = () -> i32 { let a = ticket(42); a.label }"
  reject file "import wrap; fn main = () -> i32 { let a = ticket(42); let b = clone(a); 0 }"
  IO.println "Opaque records OK: owner, callers, aliases, generics, wrappers, Copy, Move and public API"
