# Accord v2

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25745549.svg)](https://doi.org/10.5281/zenodo.25745549)

*Assisted by: Gemini Neon, GPT Astra*

Accord 是一门使用 Lean 实现的实验性编程语言。编译器在运行前检查资源移交和借用，在作用域出口安排清理。可以直接解释执行，也可以将已支持的程序生成 C11，交给 Clang 编译。

[快速入门](docs/Quickstart.md) · [语言手册](docs/language/README.md) · [示例](examples/README.md) · [资源模型与证明](docs/theory/README.md) · [实验与复现](bench/README.md) · [技术报告（EN）](docs/TechnicalReport.md) · [技术报告（中文）](docs/TechnicalReport.zh.md)

## 第一个程序

```accord
fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    b.write(42);
    b.read()
}
```

`let b = a` 把对象交给 `b`。程序返回 42，退出作用域时自动释放对象。试试把最后一行改成 `a.read()`，检查器会报告 `MOVED`。即使把这次读取放在不会执行的分支里，[程序也会被拒绝](examples/invalid/moved.ac)。

**旧项目升级**　[调用语法](docs/language/README.md#参数组与调用)已统一使用括号。请将 `f x y` 改成 `f(x, y)`，将 `Vec T` 改成 `Vec(T)`，将 `r |?` 改成 `r.try!()`。编译器和标准库需要一起更新。

计数池、显式 GC、实验容器和扩展宏已单独放入 `accord-boost`。使用过这些模块的项目请参照[导入迁移表](stdlib/README.md#外部扩展)声明本地依赖。

## 构建与验证

用 elan 安装 [lean-toolchain](lean-toolchain) 指定的 Lean。在仓库根目录运行以下命令。首次获取 Mathlib 和缓存需要联网。

```sh
lake exe cache get Mathlib.Data.Set.Basic Mathlib.Algebra.GroupWithZero.Defs
lake build
lake build accord
lake exe accord --trace examples/move.ac
```

[移交示例](examples/move.ac)从 7 加到 42。`--trace` 展示实际执行的资源操作，`--check` 只检查源码。运行 `lake exe accord --check examples/invalid/moved.ac` 可以复现上面的反例。

| 想做什么 | 命令 | 从哪里读 |
| --- | --- | --- |
| 单独构建数学库 | `lake build SHITalgebra` | [E 的定义、定理与反例](docs/theory/Guide.md) |
| 构建语言库并检查回归 | `lake build Accord` | [源码入口](Accord.lean) · [架构](docs/architecture/README.md) |
| 构建命令行工具 | `lake build accord` | [Main.lean](Main.lean) · [标准库目录](stdlib/README.md) |

`import SHITalgebra` 可单独使用数学模型。`import Accord` 提供语言的检查与执行入口。两个库共用[一份 Lake 配置](lakefile.toml)，只有语言实现需要引用数学库。

## 用 Clang 运行

Windows x64 使用装有 C++ 工具和 Windows SDK 的 x64 Developer PowerShell。

```powershell
lake exe accord --native examples/move.ac
lake exe accord --build demo.exe examples/move.ac
.\demo.exe
```

两次运行都应输出 `42`。输出路径须与系统临时目录同卷，且文件尚不存在。用 `--emit-c` 查看生成的 C11 源码。

## 验证边界

**资源可靠性（Soundness）证明已完成，范围止于 L1 参考解释器。** 对通过 `checkProgram` 的程序，[Lean 定理](Accord/Proof/Soundness.lean)保证主过程和实际进入的子调用遵守资源移交与借用规则。解释器一旦为整槽读写或移动扣除步数，该操作就能完成。主过程正常结束时，资源表清空，分配额度恢复。执行中断时，已完成的前缀仍然安全，但不保证回滚或完成清理。详见[证明边界](docs/theory/reference/Interpreter.md#验证边界)。

**C11 后端仅做工程验证。** 上例的 `let b = a` 可以编译成一次指针赋值，旧变量仍保存同一地址。要证明生成代码中的访问和释放都合法，还得形式化所用的 C 指针语义和对象生命周期，并排除未定义行为。Accord 将这项证明限定在自身的资源语义内。原生执行仍需信任 C11 代码生成器、Clang 工具链和外部实现。只向 `--host` 传入可信代码。

- [对照测试](Tests/Checks/CheckC11.lean)比较解释器与原生程序的返回值、错误及分配和释放次数。测试结果只覆盖所运行的用例。见[复查命令](Tests/README.md#专项检查)。
- [Lean 复核记录](docs/theory/reference/Verification.md)说明各组证明的适用范围。
- [基准说明](bench/README.md)区分仓库内可运行的实验和需要外部输入的历史测量。

---

<details>
<summary>🍽️ Kitchen Credits</summary>

<p align="center">
  <img src="docs/assets/shockingly-delicious.jpg" width="480" alt="震撼美味 — lazabanma, Gemini Neon, GPT Astra" />
</p>

<p align="center">
  <sub>lazabanma · Gemini Neon · GPT Astra<br/>Character design inspired by 长了呆毛的薰 · Meme pose inspired by Doro "Shockingly Delicious"</sub>
</p>

</details>
