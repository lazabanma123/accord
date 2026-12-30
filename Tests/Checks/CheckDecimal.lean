import Accord.Interpreter
import Accord.Backend.Native

/-! 同一输入在字面量解析、运行期标准库、C11 间逐位对照。前六项来自旧 SQL 快照。 -/
open Accord

-- some bits 配 none 文本表示可读但不可按六位小数显示。
private def midpoint := "1.00000000000000011102230246251565404236316680908203125"

private def cases : List (String × Option UInt64 × Option String) :=
  [("0.000001", some 0x3eb0c6f7a0b5ed8d, some "0.000001"),
   ("1e-7", some 0x3e7ad7f29abcaf48, some "0"),
   ("1.2345678", some 0x3ff3c0ca2a5b1d5d, some "1.234568"),
   ("9223372036854.775807", some 0x42a0c6f7a0b5ed8d, some "9223372036854.775391"),
   ("9223372036854.7758070", some 0x42a0c6f7a0b5ed8d, some "9223372036854.775391"),
   ("1e15", some 0x430c6bf526340000, none),
   ("-0", some 0x8000000000000000, some "0"),
   ("-0.00000049", some 0xbea07111652d2b5c, some "0"),
   ("-0.0000005", some 0xbea0c6f7a0b5ed8d, some "-0.000001"),
   ("+.125e+2", some 0x4029000000000000, some "12.5"),
   ("1.9999996", some 0x3fffffff94a03595, some "2"),
   ("0.1", some 0x3fb999999999999a, some "0.1"),
   ("0e100000", some 0, some "0"),
   (midpoint, some 0x3ff0000000000000, some "1"),
   ("1.00000000000000033306690738754696212708950042724609375", some 0x3ff0000000000002, some "1"),
   ("1.7976931348623157e308", some 0x7fefffffffffffff, none),
   ("2.2250738585072014e-308", some 0x0010000000000000, some "0"),
   ("2.225073858507201e-308", some 0x000fffffffffffff, some "0"),
   ("5e-324", some 1, some "0")] ++
   ["", ".", "e", "-", "+.", "1e", "1e+", "1e1e2", "1.2.3", "0x10", "1 ", " 1",
    "NaN", "inf", "1\x00", "1e-324", "1.7976931348623159e308"].map (·,none,none)

-- 打包短文本以免每个字节都生成一个函数调用。用同一 Vec 的相邻区间检验边界。
private def pack (text : String) : String := Id.run do
  let bytes := text.toUTF8
  let mut src := ""
  for i in [:bytes.size:8] do
    let chunk := bytes.extract i (i+8)
    let n := chunk.data.foldr (fun b acc => 256 * acc + b.toNat) 0
    src := src ++ s!"    if writeBytes(input, {n}, {chunk.size})" ++ " == false { return -1; }\n"
  return src

private def header := r#"
import std.numeric.float;
import std.text.string;

fn writeBytes = (input: mut Vec(u8), data: u64, count: usize) -> Bool {
    let word = data;
    let i: usize = 0;
    while i < count {
        let c = as_overflow(u8, word & 255);
        let status = vec.try_push(input, c.value);
        match status { Ok(_) => {} Err(_) => { return false; } }
        word = word >> 8;
        i = i + 1;
    }
    true
}

fn checkRow = (input: ref Vec(u8), out: mut Vec(u8), start: usize, stop: usize, limit: usize, bits: u64) -> Bool {
    let before = vec.len(out);
    let parsed = float.parse(input, start, stop);
    match parsed {
        None => { return bits == 0xffffffffffffffff; }
        Some(number) => {
            if f64_to_bits(number) != bits { return false; }
            let result = float.append_decimal6(out, number);
            match result {
                Err(e) => {
                    if limit != stop { return false; }
                    if vec.len(out) != before { return false; }
                    match e { InvalidLayout => { return true; } OutOfMemory => { return false; } }
                }
                Ok(_) => {
                    if limit == stop { return false; }
                    if (vec.len(out)) - before != limit - stop { return false; }
                    let i = stop;
                    while i < limit {
                        let wanted = vec.get(input, i);
                        let actual = vec.get(out, before + (i - stop));
                        match wanted {
                            None => { return false; }
                            Some(a) => {
                                match actual {
                                    None => { return false; }
                                    Some(b) => { if a != b { return false; } }
                                }
                            }
                        }
                        i = i + 1;
                    }
                    return true;
                }
            }
        }
    }
}

fn run = (input: mut Vec(u8), out: mut Vec(u8)) -> i32 {
    let outside = float.parse(input, 0, 1);
    match outside { None => {} Some(_) => { return -2; } }
    let invalid = float.parse(input, 1, 0);
    match invalid { None => {} Some(_) => { return -3; } }
"#

private def footer := r#"
    // 旧名仍能在已有文本后追加舍入后的十进制数字。
    let before = vec.len(out);
    let legacy = float.format6(out, -1.2345678);
    match legacy { Err(_) => { return -6; } Ok(_) => {} }
    if string.eq_range(out, before, vec.len(out), "-1.234568") == false { return -7; }
    42
}

fn main = () -> i32 {
    let a = vec.try_new(u8, 1024);
    match a {
        Err(_) => { return -4; }
        Ok(input) => {
            let b = vec.try_new(u8, 256);
            match b {
                Err(_) => { return -5; }
                Ok(out) => { return run(input, out); }
            }
        }
    }
}
"#

def main : IO Unit := do
  let zeros := String.ofList (List.replicate 4095 '0')
  for (text,bits) in [(zeros ++ "1", some 0x3ff0000000000000), (zeros ++ "10", none),
      (midpoint ++ (zeros.take 1500).toString ++ "1", some 0x3ff0000000000001)] do
    unless Decimal.parseBits text == bits do throw (IO.userError "长尾或输入长度边界错误")
  let mut src := header
  let mut start := 0
  for (text,bits,formatted) in cases, i in [:cases.length] do
    unless Decimal.parseBits text == bits do throw (IO.userError s!"{text}: 字面量解码错误")
    let stop := start + text.utf8ByteSize
    let limit := stop + (formatted.getD "").utf8ByteSize
    src := src ++ pack (text ++ formatted.getD "")
    src := src ++ s!"    if checkRow(input, out, {start}, {stop}, {limit}, {bits.getD 0xffffffffffffffff})" ++
      " == false { return " ++ toString (i+100) ++ "; }\n"
    start := limit
  let program ← IO.ofExcept (checkProgram (src ++ footer))
  let out ← IO.ofExcept (program.run (fuel := 10000000))
  unless out.value == 42 do throw (IO.userError s!"解释器返回 {out.value}，100 起按用例顺序编号")
  let code ← IO.ofExcept program.emitC
  let native ← IO.FS.withTempDir fun dir => do
    let exe ← Native.compile (← Native.clang) dir code (audit := true)
    IO.Process.output {cmd := exe.toString}
  unless native.exitCode == 0 && native.stdout.trimAscii == "42" &&
      native.stderr.trimAscii == "alloc=2 free=2" do
    throw (IO.userError s!"C11 {native.exitCode} {native.stdout}{native.stderr}")
  IO.println s!"Decimal OK: {cases.length} cases, 3 long literals, binary64 bits and six-place formatting"
