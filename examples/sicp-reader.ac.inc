// 输入适配只需给出 byte_at(i)，末尾返回 0。pos 通过 Accord 写回。
// 此处只读一个 S 表达式，不做求值。
fn skip_space = pos: i32 -> () {
    while byte_at pos > 0 {
        if byte_at pos > 32 { break; }
        pos = pos + 1;
    }
    ()
}

fn delimiter = ch: i32 -> Bool {
    if ch <= 32 { return true; }
    if ch == 40 { return true; }
    ch == 41
}

// a..z 和 ? 分别占 1..27，六位 32 进制可放进 i32，无需字符串表。
fn intern = code: i32 -> (i64 -> i32) {
    if code == 18529925 { return atom (-110); }  // quote
    if code == 404129921 { return atom (-111); } // lambda
    if code == 294 { return atom (-112); }       // if
    if code == 114131 { return atom (-124); }    // cons
    if code == 3122 { return atom (-125); }      // car
    if code == 3218 { return atom (-126); }      // cdr
    if code == 1719739 { return atom (-127); }   // atom?
    atom ((-200) - code)
}

fn read_atom = pos: i32 -> (i64 -> i32) {
    let first = byte_at pos;
    if delimiter (byte_at (pos + 1)) {
        pos = pos + 1;
        if first == 43 { return atom (-120); }  // +
        if first == 45 { return atom (-121); }  // -
        if first == 42 { return atom (-122); }  // *
        if first == 61 { return atom (-123); }  // =
        pos = pos - 1;
    }
    if first == 45 { pos = pos + 1; }
    let start = pos;
    let digit = byte_at pos;
    if digit >= 48 {
        if digit <= 57 {
            let n = 0;
            while delimiter (byte_at pos) == false {
                let c = byte_at pos;
                if c < 48 { return error; }
                if c > 57 { return error; }
                n = n * 10 + (c - 48);
                pos = pos + 1;
            }
            if first == 45 { return number (0 - n); }
            return number n;
        }
    }
    if first == 45 { return error; }
    let id = 0;
    while delimiter (byte_at pos) == false {
        if pos - start == 6 { return error; }
        let c = byte_at pos;
        if c == 123 { return error; }
        if c == 63 { c = 123; }
        if c < 97 { return error; }
        if c > 123 { return error; }
        id = 32 * id + (c - 96);
        pos = pos + 1;
    }
    intern id
}

fn read_expr = pos: i32 -> (i64 -> i32) {
    skip_space pos;
    let ch = byte_at pos;
    if ch == 0 { return error; }
    if ch == 41 { return error; }
    if ch == 40 {
        pos = pos + 1;
        return read_list pos;
    }
    if ch == 39 {
        pos = pos + 1;
        let quoted = read_expr pos;
        if quoted 1 == -104 { return error; }
        return two (atom (-110)) quoted;
    }
    read_atom pos
}

fn read_list = pos: i32 -> (i64 -> i32) {
    skip_space pos;
    if byte_at pos == 41 {
        pos = pos + 1;
        return nil;
    }
    let x = read_expr pos;
    if x 1 == -104 { return error; }
    let xs = read_list pos;
    if xs 1 == -104 { return error; }
    cons x xs
}

fn read_program = () -> (i64 -> i32) {
    let pos = 0;
    let program = read_expr pos;
    skip_space pos;
    if byte_at pos != 0 { return error; }
    program
}
