// 归还目标由实验编译入口补齐。拒收时 back 仍归库所有。
// 负标签仅用来观察拒收，不是语言的错误码。back 在这里沿普通 Release 清理。
fn settle = (rt: mut RcRuntime, h: Rc i32) -> () {
    let refused = rt.give_back h;
    match refused {
        Some back => {
            let key = back.token.read ();
            rt.tag = 0 - key;
        }
        None => {}
    }
    ()
}

// 中途移动创建池并复用原名。两个池同标签，在成功臂结束时归还。
fn renamed = a: Arena -> b: Arena -> i32 {
    let rt = RcRuntime a 11 None 0;
    let peer = RcRuntime b 11 None 0;
    let made = rt.new 32;
    let actual = rt;
    let rt = peer;
    match made {
        Ok h => {
            let item = h;
            let key = item.token.read ();
        }
        Err _ => { return -2; }
    }
    if rt.count != 0 { return -3; }
    if actual.count != 0 { return -4; }
    let value = load actual.data;
    match value { Some _ => { return -5; } None => { return 42; } }
}

// 在普通的调用者中观察清理后的计数和拒收分支。
fn observed = rt: mut RcRuntime -> i32 {
    let n = early rt;
    if n != 32 { return -3; }
    if rt.tag < 0 {
        if rt.count != 1 { return -4; }
        return rt.tag;
    }
    rt.count
}
