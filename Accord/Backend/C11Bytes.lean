import Accord.Backend.C11Host

/-! C 导出库的临时字节视图。C 仍负责实际对象的长度、可写性和线程间同步。
    包装在调用前登记地址区间，检查本次调用与同线程重入，不在堆上分配或复制载荷。 -/
namespace Accord.ByteView

def slice (write : Bool) := if write then "ac_slice_u8" else "ac_const_slice_u8"

def types := r#"#ifndef ACCORD_BYTE_VIEWS
#define ACCORD_BYTE_VIEWS
/* Storage must remain valid until the entry returns. Callbacks receive only
   the indicated subrange, synchronously. Never retain or concurrently access it. */
typedef struct { uint8_t *ptr; size_t len; } ac_slice_u8;
typedef struct { const uint8_t *ptr; size_t len; } ac_const_slice_u8;
#endif"#

def window := r#"typedef struct {
    const uint8_t *read;
    uint8_t *write;
    size_t length;
} ac_byte_window;
_Static_assert(sizeof(uintptr_t) == sizeof(size_t), "ByteView needs flat addresses");
_Static_assert(sizeof(size_t) <= sizeof(uint64_t), "unsupported address width");"#

private def threadLoans := r#"#ifdef _MSC_VER
static __declspec(thread) ac_loan *ac_live_loans;
#else
static _Thread_local ac_loan *ac_live_loans;
#endif
"#

-- 无回调的独立库只需本次导出入口的栈上链表。允许宿主重入时沿用线程局部表。
def tracking (freestanding : Bool) := r#"typedef struct ac_loan {
    const void *address;
    size_t size;
    int write;
    struct ac_loan *prior;
} ac_loan;
"# ++ (if freestanding then "" else threadLoans) ++ r#"

static void ac_enter_loan(ac_loan **head, ac_loan *loan, const void *address, size_t size, int write) {
    if (!address && size) ac_fail("NULL_ARGUMENT");
    if (size > PTRDIFF_MAX || size > UINTPTR_MAX - (uintptr_t)address) ac_fail("BYTE_RANGE");
    for (ac_loan *other = *head; other; other = other->prior) {
        if (size && other->size && (write || other->write) &&
            ac_overlap(address, size, other->address, other->size)) ac_fail("ALIAS");
    }
    loan->address = address;
    loan->size = size;
    loan->write = write;
    loan->prior = *head;
    *head = loan;
}"#

def prototype? (name : String) : Action → Option String
  | .visit write => some s!"extern void accord_host_{name}({slice write} v);"
  | _ => none

-- 读写能力和数据地址分开保存，静态只读入口不会把 const 指针转成可写指针。
def body (name : String) (op : Action) : List String :=
  let write := op == .write || op == .visit true
  let receiver := if write then "(*out1)" else "r1"
  let begin := [s!"const ac_byte_window *v = {receiver}->handle;"] ++
    (if write then ["if (!v->write && v->length) ac_fail(\"READ_ONLY\");"] else [])
  let index := ["if (v2.bits >= v->length) ac_fail(\"BYTE_RANGE\");"]
  begin ++ match op with
  | .len => ["return ac_num(v->length, 0);"]
  | .address => ["return ac_num((uintptr_t)v->read, 0);"]
  | .read => index ++ ["return ac_num(v->read[v2.bits], 0);"]
  | .write => index ++ ["if (v3.bits > UINT8_MAX) ac_fail(\"BYTE_VALUE\");",
      "v->write[v2.bits] = (uint8_t)v3.bits;", "return ac_num(0, 0);"]
  | .visit mutable =>
    let ptr := if mutable then "v->write" else "v->read"
    ["if (v2.bits > v->length || v3.bits > v->length - v2.bits) ac_fail(\"BYTE_RANGE\");",
     s!"{slice mutable} child = " ++ "{" ++ s!"v2.bits ? {ptr} + v2.bits : {ptr}, (size_t)v3.bits" ++ "};",
     s!"accord_host_{name}(child);", "return ac_num(0, 0);"]

end Accord.ByteView
