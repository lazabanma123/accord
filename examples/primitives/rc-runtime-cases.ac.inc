// 由 RuntimeChecks.lean 与 rc-runtime.ac 的定义拼接，每个入口独立执行。
// 回调只拿到读出的整数，提前返回不会跳过外层归还。
fn with_value = rt: mut RcRuntime -> value: i32 -> body: (i32 -> i32) -> i32 {
    let made = rt.new value;
    match made {
        Ok h => {
            let payload = rt.read h;
            let answer = -1;
            match payload { Some n => { answer = body n; } None => {} }
            let rejected = rt.give_back h;
            match rejected { Some _ => { return -2; } None => { return answer; } }
        }
        Err _ => { return -3; }
    }
}

fn add_ten = n: i32 -> i32 {
    if n == 32 { return n + 10; }
    0
}

fn scoped = rt: mut RcRuntime -> i32 {
    let answer = rt.with_value 32 add_ten;
    if rt.count != 0 { return -4; }
    let empty = load rt.data;
    match empty { Some _ => { return -5; } None => { return answer; } }
}

fn exhausted = rt: mut RcRuntime -> i32 {
    let made = rt.new 32;
    match made {
        Ok first => {
            let copied = keep rt first;
            match copied { Ok _ => { return -1; } Err _ => {} }
            if rt.count != 0 { return -2; }
            let val = load rt.data;
            match val { Some _ => { return -3; } None => { return 0; } }
        }
        Err _ => { return -4; }
    }
}

// 下列三个实验记录错误协议仍能通过检查的现象。
fn early = rt: mut RcRuntime -> i32 {
    let made = rt.new 32;
    match made {
        Ok first => {
            let moved = first;
            let value = rt.read moved;
            match value { Some n => { return n; } None => { return -1; } }
        }
        Err _ => { return -2; }
    }
}

fn stale_count = rt: mut RcRuntime -> i32 {
    let answer = early rt;
    if answer != 32 { return -3; }
    rt.count
}

fn plain_clone = rt: mut RcRuntime -> i32 {
    let made = rt.new 32;
    match made {
        Ok h => {
            let copy = clone h;
            let rejected = rt.give_back h;
            match rejected { Some _ => { return -3; } None => {} }
            let val = rt.read copy;
            match val { Some n => { return n; } None => { return -1; } }
        }
        Err _ => { return -2; }
    }
}

fn same_tag = a: Arena -> b: Arena -> i32 {
    let left = RcRuntime a 11 None 0;
    let right = RcRuntime b 11 None 0;
    let one = left.new 32;
    let two = right.new 99;
    if right.count != 1 { return -1; }
    match one {
        Ok first => {
            let val = right.read first;
            match val { Some n => { return n; } None => { return -2; } }
        }
        Err _ => { return -3; }
    }
}

// 下方用例只替换 one 的初始化式或被替换的池，比较检查器的判断。
fn single = () -> i32 {
    let made = Arena.try_new 4;
    match made {
        Ok arena => {
            let rt = RcRuntime arena 11 None 0;
            let value = scoped rt;
            return value;
        }
        Err _ => { return -10; }
    }
}

fn choose = pick_left: Bool -> a: mut RcRuntime -> b: mut RcRuntime -> Result (Rc i32) AllocError {
    if pick_left { return a.new 32; }
    b.new 32
}

fn branch = a: Arena -> b: Arena -> i32 {
    let left = RcRuntime a 11 None 0;
    let right = RcRuntime b 22 None 0;
    let one = choose true left right;
    match one {
        Ok h => {
            let fresh = Arena.try_new 4;
            match fresh { Ok pool => { right.tickets = pool; } Err _ => { return -2; } }
            let answer = h.token.read ();
            let rest = left.give_back h;
            match rest { Some _ => { return -3; } None => { return answer; } }
        }
        Err _ => { return -1; }
    }
}

// 将凭证带出局部 Runtime，必须被拒绝。
fn escape = arena: Arena -> Result (Rc i32) AllocError {
    let rt = RcRuntime arena 11 None 0;
    rt.new 32
}

fn main = () -> i32 {
    let made = Arena.try_new 4;
    match made {
        Ok arena => {
            let handle = escape arena;
            match handle { Ok h => { return h.token.read (); } Err _ => { return -1; } }
        }
        Err _ => { return -2; }
    }
}
