import Std

/-! 在仓库根目录运行 lake build accord，再运行
    lake env lean --run Tests/Checks/CheckParentRelease.lean。
    使用真实 CLI、解释轨迹和原生输出检查纯标量 Move 结构的归还。 -/
open System

private def common := "import std.core.release;
import std.core.option;
struct Pool { count: i32 }
struct Ticket { id: i32 }
"

private def issue := "
fn issue = p: mut Pool -> Ticket parent!(p) {
    p.count = p.count + 1;
    Ticket(7)
}
"

private def giveBack := "
fn give_back = (p: mut Pool, h: Ticket) -> () {
    p.count = p.count - 1;
    ()
}
"

private def hook := "
impl Release for Ticket {
    fn release = self: Ticket -> () { parent.give_back(self); }
}
"

private def library := common ++ issue ++ giveBack ++ hook
private def simple (body : String) :=
  "fn main = () -> i32 { let p = Pool(0); " ++ body ++ " p.count }"

-- 移交凭证后遮蔽接收者。返回外层池的实际计数，漏归还或归错池均会得到 1。
private def shadow := simple "
    {
        let h = issue(p);
        let p = Pool(99);
        let moved = h;
        if moved.id != 7 { return -1; }
        if p.count != 99 { return -2; }
    }
"

-- 返回表达式先于清理求值。对同名新池错误地减一会触发 i32 溢出。
private def renamed := "
fn main = () -> i32 {
    let p = Pool(0);
    let h = issue(p);
    let original = p;
    let p = Pool(-2147483648);
    let moved = h;
    if p.count >= 0 { return -1; }
    if original.count != 1 { return -2; }
    moved.id
}
"

-- 左侧旧实例未发出凭证，移入的池需要继承右侧的归还关系。
private def assigned := "
fn main = () -> i32 {
    let original = Pool(50);
    {
        let p = Pool(0);
        let h = issue(p);
        original = p;
        let p = Pool(99);
        let moved = h;
        if p.count != 99 { return -1; }
        if moved.id != 7 { return -2; }
    }
    original.count
}
"

-- 两池起始计数与凭证编号相同。只查最终计数识别不了两次归还互换了接收者。
private def nested := "
fn route = (a: mut Pool, b: mut Pool, early: Bool) -> i32 {
    let first = issue(a);
    {
        let second = issue(b);
        if early {
            if second.id == 7 { return a.count * 10 + b.count; }
        }
    }
    if a.count != 1 { return -1; }
    if b.count != 0 { return -2; }
    first.id
}
fn main = () -> i32 {
    let a = Pool(0);
    let b = Pool(0);
    let normal = route(a, b, false);
    if normal != 7 { return -3; }
    if a.count != 0 { return -4; }
    if b.count != 0 { return -5; }
    let early = route(a, b, true);
    if early != 11 { return -6; }
    if a.count != 0 { return -7; }
    if b.count != 0 { return -8; }
    normal + early
}
"

private def optionTicket := "
fn maybe = (p: mut Pool, ok: Bool) -> Option(Ticket) parent!(p) {
    if ok {
        p.count = p.count + 1;
        return Some(Ticket(7));
    }
    None
}
fn take = (p: mut Pool, ok: Bool) -> i32 {
    let made = maybe(p, ok);
    match made {
        Some(h) => { let moved = h; return moved.id; }
        None => { return 0; }
    }
}
fn main = () -> i32 {
    let p = Pool(0);
    let empty = take(p, false);
    if empty != 0 { return -1; }
    if p.count != 0 { return -2; }
    let value = take(p, true);
    if p.count != 0 { return -3; }
    value
}
"

private def cli (dir : FilePath) (name : String) (args : Array String) : IO IO.Process.Output := do
  let exe := if Platform.isWindows then "accord.exe" else "accord"
  IO.Process.output {
    cmd := (FilePath.mk ".lake" / "build" / "bin" / exe).toString
    args := #["--source-root", dir.toString] ++ args ++ #[(dir / (name ++ ".ac")).toString] }

private def positive (dir : FilePath) (name src : String) (value : Int) (calls : Nat)
    (target := "give_back") : IO Unit := do
  IO.FS.writeFile (dir / (name ++ ".ac")) src
  for args in [#["--check"], #["--trace"], #["--heap-limit","0"], #["--native"]] do
    let out ← cli dir name args
    let expected := if args == #["--check"] then "OK" else toString value
    unless out.exitCode == 0 && out.stdout.trimAscii.toString == expected do
      throw (IO.userError s!"{name} {args}: expected {expected}, got {out.exitCode} {out.stdout}{out.stderr}")
    if args == #["--trace"] then
      let events := out.stderr.replace "\r\n" "\n" |>.splitOn "\n"
      let pair := ["Call " ++ target, "Return " ++ target]
      let actual := events.filter pair.contains
      let wanted := (List.replicate calls pair).flatten
      unless actual == wanted do
        throw (IO.userError s!"{name}: expected {calls} complete give_back calls, got {actual}\n{out.stderr}")
  IO.println s!"{name}: result {value}, give_back {calls}"

private def negative (dir : FilePath) (name src : String) (errors : List String) : IO Unit := do
  IO.FS.writeFile (dir / (name ++ ".ac")) src
  for mode in ["--check","--emit-c"] do
    let out ← cli dir name #[mode]
    unless out.exitCode == 1 && out.stdout.isEmpty && errors.any (out.stderr.contains ·) do
      throw (IO.userError s!"{name} {mode}: expected {errors}, got {out.exitCode} {out.stdout}{out.stderr}")
  IO.println s!"{name}: rejected"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  -- 手写对照不声明 Release，也不经过 parent!。相同的普通函数完成计数写回。
  let manual := common ++ (issue.replace " parent!(p)" "") ++ giveBack ++
    simple "{ let h = issue(p); let moved = h; give_back(p, moved); }"
  positive dir "manual" manual 0 1
  positive dir "shadow" (library ++ shadow) 0 1
  positive dir "renamed" (library ++ renamed) 7 1
  positive dir "assigned" (library ++ assigned) 0 1
  positive dir "nested" (library ++ nested) 18 4
  positive dir "optional" (library ++ optionTicket) 7 1
  -- 计数由库维护。保留同一个归还调用而删去减一，外层必须看到 1。
  positive dir "missing-decrement" ((library.replace "p.count - 1" "p.count + 0") ++ shadow) 1 1

  let badParent := ["PARENT:", "RELEASE:"]
  let one := simple "{ let h = issue(p); }"
  -- 保持函数体不写 p，单独检查只读来源本身不能提供归还权限。
  negative dir "readonly" (common ++
    "fn issue = p: ref Pool -> Ticket parent!(p) { Ticket(7) }" ++ giveBack ++ hook ++ one)
    ("ACCESS:" :: badParent)
  negative dir "escape" (library ++ "
    fn escape = () -> Ticket { let p = Pool(0); let h = issue(p); h }
    fn main = () -> i32 { let h = escape(); h.id }") ("SCOPE:" :: badParent)
  negative dir "replace-live-pool" (library ++ simple "let h = issue(p); p = Pool(99);")
    badParent
  negative dir "double-release" (common ++ issue ++ giveBack ++
    (hook.replace "parent.give_back(self);" "parent.give_back(self); parent.give_back(self);") ++ one)
    ("MOVED:" :: badParent)
  negative dir "manual-release" (library ++ simple "let h = issue(p); release(h);") badParent
  negative dir "moved-ticket" (library ++ simple "let h = issue(p); let next = h; let stale = h.id;")
    ["MOVED:", "PARENT:"]

  -- 声明中的 p 指向形参。内层同名的局部池不能为调用者发行凭证。
  negative dir "shadow-source" (library ++ "
    fn bad = p: mut Pool -> Ticket parent!(p) {
        { let p = Pool(0); let h = issue(p); return h; }
    }" ++ simple "{ let h = bad(p); }") badParent

  -- 归还给另一池再返回 None，不能当成只转交原凭证的函数。
  negative dir "forward-wrong-pool" (library ++ "
    fn steal = (q: mut Pool, h: Ticket) -> Option(Ticket) {
        give_back(q, h);
        None
    }" ++ simple "let q = Pool(0); { let h = issue(p); let refused = steal(q, h); }") badParent

  -- 赋值的左侧是父对象的上级路径。替换整个 box 会丢掉原来的池。
  negative dir "replace-containing-record" (library ++ "
    struct Box { pool: Pool }
    fn main = () -> i32 {
        let box = Box(Pool(50));
        {
            let p = Pool(0);
            let h = issue(p);
            box.pool = p;
            box = Box(Pool(10));
        }
        box.pool.count
    }") badParent
  negative dir "duplicate-live-ticket" (library ++ simple "let h = issue(p); let h = issue(p);")
    ["DUPLICATE:", "PARENT:"]
  negative dir "change-ticket-type" (library ++ "
    fn wrapped = p: mut Pool -> Option(Ticket) parent!(p) {
        p.count = p.count + 1;
        Some(Ticket(7))
    }" ++ simple "let h = issue(p); h = wrapped(p);") ["TYPE:", "PARENT:"]

  -- 两层普通调用后才替换父对象。只检查 relay 本身的赋值会漏掉这一条路径。
  negative dir "indirect-replacement" (library ++ "
    fn reset = x: mut Pool -> () { x = Pool(61); () }
    fn relay = x: mut Pool -> () { reset(x); () }
    " ++ simple "let h = issue(p); relay(p);") badParent
  negative dir "nested-issue" (library ++ "
    fn redirect = (q: mut Pool, t: Ticket) -> Ticket parent!(q) { t }
    " ++ simple "let q = Pool(0); let h = redirect(q, issue(p));") badParent
  negative dir "explicit-wrong-pool" (library ++
    simple "let q = Pool(0); let h = issue(p); give_back(q, h);") badParent

  -- 循环外的凭证必须仍在原位置。跳转不能把提前消费带到循环后或下一轮。
  for jump in ["break", "continue"] do
    negative dir ("consume-before-" ++ jump) (library ++ simple ("
        let h = issue(p);
        let i = 0;
        while i < 1 {
            i = i + 1;
            give_back(p, h);
            " ++ jump ++ ";
        }")) ["PARENT:", "SCOPE:", "MOVED:"]

  -- 依次经过 continue、自然回边和 break。三次都只归还本轮凭证，最后归还外层凭证。
  positive dir "loop-exits" (library ++ simple "
    {
        let keep = issue(p);
        let i = 0;
        while i < 4 {
            if p.count != 1 { return -1; }
            let local = issue(p);
            i = i + 1;
            if i == 1 { continue; }
            if i == 3 { break; }
        }
        if i != 3 { return -2; }
        if p.count != 1 { return -3; }
        if keep.id != 7 { return -4; }
    }") 0 4

  negative dir "clone-ticket" (library ++ simple "let h = issue(p); let copy = clone(h);")
    ["PARENT:", "CLONE:", "RELEASE:"]
  negative dir "unissued-ticket" (library ++ simple "let h = Ticket(7);") badParent
  negative dir "readonly-handler" (common ++ issue ++ "
    fn give_back = (p: ref Pool, h: Ticket) -> () { () }
    " ++ hook ++ one) badParent

  negative dir "clone-ref" (library ++ "
    fn copy = x: ref Ticket -> () { let dup = clone(x); () }" ++
    simple "let h = issue(p); copy(h);") badParent
  negative dir "clone-ref-option" (library ++ "
    fn copy = x: ref (Option(Ticket)) -> () { let dup = clone(x); () }" ++
    simple "let h = issue(p); let some: Option(Ticket) = Some(h); copy(some);") badParent
  positive dir "replaced" (library ++ simple "
    { let h = issue(p); h = issue(p); if p.count != 1 { return -1; } }") 0 2
  positive dir "discarded" (library ++ simple "issue(p);") 0 1
  negative dir "other-origin" (library ++ "
    fn bad = (p: mut Pool, q: mut Pool) -> Ticket parent!(p) { issue(q) }" ++
    simple "let q = Pool(0); let h = bad(p, q);") badParent

  -- 导入端也有同名函数。清理必须调用定义模块里的私有方法。
  let exported := (library.replace "struct " "pub struct ").replace "fn issue " "pub fn issue "
  IO.FS.writeFile (dir / "ticketlib.ac") (exported ++ "
    pub fn fresh = () -> Pool { Pool(0) }
    pub fn total = p: ref Pool -> i32 { p.count }")
  positive dir "module" "
    let bank = import!(ticketlib);
    fn give_back = () -> i32 { 99 }
    fn main = () -> i32 {
        let p = bank.fresh();
        { let h = bank.issue(p); }
        bank.total(p)
    }" 0 1 "give_back#mod#ticketlib"

  positive dir "shadow-method" (library ++
    simple "{ let give_back = 3; let h = issue(p); }") 0 1
  positive dir "result" ((library.replace "import std.core.option;" "import std.core.result;") ++ "
    fn try_issue = (p: mut Pool, ok: Bool) -> Result(Ticket, i32) parent!(p) {
        if ok {
            let h = issue(p);
            return Ok(h);
        }
        Err(5)
    }
    fn main = () -> i32 {
        let p = Pool(0);
        { let good = try_issue(p, true); let bad = try_issue(p, false); if p.count != 1 { return -1; } }
        p.count
    }") 0 1
