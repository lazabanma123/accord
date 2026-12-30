# 三角函数、取整与数值转换

`import std.numeric.math;` 提供浮点运算。`sin(x)` 和 `cos(x)` 是模块函数，保留 `math.sin(x)` 和 `math.cos(x)` 两个限定入口。`import std.numeric.num;` 同时导入 `std.core.option`，可把转换失败留给调用者处理。两者均使用普通 Accord 源码。

```accord
import std.numeric.math;
import std.numeric.num;

fn main = () -> i32 {
    let sample = math.clamp(sin(1.5707963267948966), -1.0, 1.0);
    let value = num.try_i32(math.round(sample * 42.0));
    match value {
        Some(n) => { return n; }
        None => { return 1; }
    }
}
```

## [std.numeric.math](../../stdlib/numeric/math.ac)

- `math.sin(x)`、`math.cos(x)` 接受绝对值不超过 1048576 的弧度值。越界、无穷或 NaN 返回 NaN。正弦保留零的符号，余弦在正负零处均为 1。长时间运行的振荡器应保持相位在一个周期内。
- `math.ceil(x)` 向上取整。`math.round(x)` 取最近整数，半整数向远离零的方向取整。两者均返回 `f64`，保留有符号零和无穷，NaN 仍为 NaN。
- `math.clamp(x, lo, hi)` 将值限制到闭区间。上下界相等时区间有效。上下界颠倒或任一参数为 NaN 时返回 NaN。

正余弦把角度按 π/2 分段，分两次减去高位和低位以限制相消误差。在约 [−π/4, π/4] 上，余弦保留到 16 次，正弦保留到 17 次。按精确算术，在 |r| ≤ 0.786 时，交错级数的余项不超过首个省略项的绝对值。两者均可用 0.786¹⁸ / 18! 作上界，小于 3 × 10⁻¹⁸。角度归约和浮点计算另有舍入误差。[回归样例](../../Tests/fixtures/math89.ac)用 2 × 10⁻¹⁵ 的绝对误差容限核对若干象限与端点。这一容限只用于样例，未证明全域误差界或正确舍入。

## [std.numeric.num](../../stdlib/numeric/num.ac)

| 调用 | 结果 |
| --- | --- |
| `num.from_i32(x)` | 精确转换为 `f64`。已有的 `i64_to_f64` 可接收 `i64`。 |
| `num.from_usize(x)`、`num.from_u64(x)` | 返回 `f64`。至 2⁵³ 为止的非负整数都可精确表示，之后可能舍入。最大 `u64` 会舍入至 2⁶⁴，无法再转回。 |
| `num.try_i32(x)`、`num.try_i64(x)` | 有限 `f64` 向零截断后能放入目标类型时返回 `Some(n)`。非有限值和越界值返回 `None`。 |
| `num.try_u64(x)`、`num.try_usize(x)` | 同上，另拒绝严格负数，包括 −0.1。接受 −0。容量和下标需符合目标平台的 `usize` 位宽。 |
| `num.round_f32(x)` | 模拟一次 binary32 舍入，返回值仍为 `f64`。最近值中点取偶，支持次正规数、带符号的零与上溢至同号无穷。非有限输入原样返回。 |

[转换样例](../../Tests/fixtures/math89-num.ac)覆盖正负边界和浮点中点。需要最近整数时先调用 `math.round`。需要模拟多步单精度运算时，在每个应舍入的位置调用 `num.round_f32`，其余运算仍用 binary64。

## 浮点数的十进制输出

导入 [`std.numeric.float`](../../stdlib/numeric/float.ac) 后，`float.append_decimal6(out, value)` 把 `f64` 的十进制文本追加到 `Vec(u8)`，返回 `Result((), AllocError)`。小数部分最多保留六位，省去末尾的零。比如 `1.2345678` 写成 `1.234568`，`1.9999996` 写成 `2`，舍入为零的负数写成 `0`。

无穷、NaN 和绝对值大于或等于 10¹⁵ 的输入会返回 `Err(InvalidLayout)`，不修改 `out`。扩容失败时返回 `Err(OutOfMemory)`，已追加的前缀会保留。旧名 `float.format6(out, value)` 仍可使用，行为相同。运行 `lake env lean --run Tests/Checks/CheckDecimal.lean` 可对照解释器和原生输出。
