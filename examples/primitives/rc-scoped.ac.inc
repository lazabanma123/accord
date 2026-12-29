// 与 early 对照。手写归还和生成的归还都必须保留读取结果。
fn manual = rt: mut RcRuntime -> i32 {
    let made = rt.new 32;
    match made {
        Ok first => {
            let held = first;
            let value = rt.read held;
            let refused = rt.give_back held;
            match refused { Some _ => { return -900; } None => {} }
            match value { Some n => { return n; } None => { return -1; } }
        }
        Err _ => { return -2; }
    }
}

// 先求值，后清理。过早归还会读到 0。两个出口都需要归还。
fn snapshot = rt: mut RcRuntime -> flag: Bool -> i32 {
    let made = rt.new 32;
    match made {
        Ok h => {
            if flag { return rt.count; } else { return -7; }
        }
        Err _ => { return -2; }
    }
}

// 两个池都用 11。另一个池持有 99，调用结束后应仍能读取和归还。
fn paired = a: Arena -> b: Arena -> i32 {
    let active = RcRuntime a 11 None 0;
    let other = RcRuntime b 11 None 0;
    let existing = other.new 99;
    match existing {
        Ok h => {
            let n = early active;
            if n != 32 { return -3; }
            if active.count != 0 { return -4; }
            let left = load active.data;
            match left { Some _ => { return -5; } None => {} }
            if other.count != 1 { return -6; }
            let right = other.read h;
            let rest = other.give_back h;
            match rest { Some _ => { return -8; } None => {} }
            match right { Some x => { return x; } None => { return -9; } }
        }
        Err _ => { return -10; }
    }
}

// 凭证跨过选择分支，由改写后的选择函数带回实际来源。
fn uncertain = a: mut RcRuntime -> b: mut RcRuntime -> flag: Bool -> i32 {
    let made = choose flag a b;
    match made {
        Ok h => {
            let moved_handle = h;
            return moved_handle.token.read ();
        }
        Err _ => { return -2; }
    }
}

// 两个池的标签和载荷完全相同。对照池先持有一张凭证。
// 被测函数只归还自己的凭证，错误分派会被两个计数和载荷检查发现。
fn check_peer = empty: mut RcRuntime -> live: mut RcRuntime -> other: Rc i32 -> i32 {
    if empty.count != 0 { return -11; }
    if live.count != 1 { return -12; }
    let gone = load empty.data;
    match gone { Some _ => { return -13; } None => {} }
    let value = live.read other;
    let rest = live.give_back other;
    match rest { Some _ => { return -14; } None => {} }
    match value { Some n => { return n; } None => { return -15; } }
}

fn routed_new = x: Arena -> y: Arena -> flag: Bool -> i32 {
    let left = RcRuntime x 11 None 0;
    let right = RcRuntime y 11 None 0;
    let peer = choose (flag == false) left right;
    match peer {
        Ok h => {
            let n = uncertain left right flag;
            if n != 11 { return -10; }
            if flag { return check_peer left right h; }
            return check_peer right left h;
        }
        Err _ => { return -16; }
    }
}

// 故意让 true 走第二个池，防止改写按形参顺序猜测分支来源。
fn pick_copy = flag: Bool -> a: mut RcRuntime -> b: mut RcRuntime ->
               ha: ref (Rc i32) -> hb: ref (Rc i32) -> Result (Rc i32) AllocError {
    if flag { return b.share hb; }
    a.share ha
}

fn use_copy_here = a: mut RcRuntime -> b: mut RcRuntime -> flag: Bool ->
                   ha: ref (Rc i32) -> hb: ref (Rc i32) -> i32 {
    let made = pick_copy flag a b ha hb;
    match made {
        Ok copy => { return a.count * 10 + b.count; }
        Err _ => { return -2; }
    }
}

// 只有两份原凭证留下。用完后各自归还，验证载荷没有被提前释放。
fn drain = rt: mut RcRuntime -> h: Rc i32 -> i32 {
    if rt.count != 1 { return -21; }
    let value = rt.read h;
    let rest = rt.give_back h;
    match rest { Some _ => { return -22; } None => {} }
    if rt.count != 0 { return -23; }
    match value { Some n => { return n; } None => { return -24; } }
}

fn routed_share = x: Arena -> y: Arena -> flag: Bool -> i32 {
    let left = RcRuntime x 11 None 0;
    let right = RcRuntime y 11 None 0;
    let one = left.new 32;
    let two = right.new 32;
    match one {
        Ok first => {
            match two {
                Ok second => {
                    let seen = use_copy_here left right flag first second;
                    let l = drain left first;
                    if l != 32 { return -25; }
                    let r = drain right second;
                    if r != 32 { return -26; }
                    return seen;
                }
                Err _ => { return -27; }
            }
        }
        Err _ => { return -28; }
    }
}
