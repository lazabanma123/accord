# 用 Accord 函数写 Lisp 求值器

在仓库根目录运行。两个示例可单独复制给现有解释器，求值器共用相同的源码。前半段定义数据、环境和 eval/apply，末尾的 demo 组装输入。

```sh
lake build
lake env lean --run Main.lean examples/sicp-l1.ac
lake env lean --run Main.lean --l2-steps 1000000 examples/sicp-l2.ac
```

两个程序都输出 42。[L1](sicp-l1.ac) 在运行时用闭包算出 40 + 2。[L2](sicp-l2.ac) 在编译时算出 6 × 7，if 的另一支引用了未绑定的名字。这两次计算都把结果放入列表，再把下面的表达式交给用 Lisp 表达的求值器。

```lisp
((lambda (x) x) (car '(42 99)))
```

## 自己换一个程序

[输入适配器](Sicp.lean)把命令行参数逐字节装进一个 Accord 函数，替换样例的 demo，复用选定文件的 main。直接运行上述两个文件时用不到适配器。文本到 S 表达式的转换由 [Accord 阅读器](sicp-reader.ac.inc)完成。

```sh
lake env lean --run examples/Sicp.lean l1 eval '(((lambda (x) (lambda (y) (+ x y))) 40) 3)'
lake env lean --run examples/Sicp.lean l2 eval '(if 0 absent 7)'
lake env lean --run examples/Sicp.lean l1 eval '((lambda (f) (f f 4)) (lambda (g n) (if (= n 0) 1 (* n (g g (- n 1))))))'
lake env lean --run examples/Sicp.lean l2 meta "((lambda (x) x) (car '(37 99)))"
```

依次得到 43、7、24 和 37。第三个程序把函数作为参数传给自己，计算 4 的阶乘。每条命令都可以交换 l1 和 l2。

## 两次求值

- **eval** 由 Accord 的 `eval` 识别特殊形式，普通调用先求操作符与实参。`apply` 区分原语与复合过程，后者在定义处保存的环境上绑定实参，再求函数体。环境和表达式树都由函数表示。查看 `node`、`car`、`cdr` 可以看到路径如何选择子树。
- **meta** 多走一层。文件中 `evaluator` 构造的值是一段 Lisp lambda 的语法树。外层 eval 把它变成过程，并将过程自身、引用的输入和初始环境传进去。内层用函数表示环境，遇到 lambda 就返回一个捕获旧环境的新函数。参数名命中时返回实参，否则委托给外层环境。最后一行应用规则先分别求操作符与操作数，再由宿主 Lisp 执行一元调用。

```lisp
(lambda (ev e env)
  (if (atom? e) (env e)
      (if (= (car e) (quote quote)) (car (cdr e))
          (if (= (car e) (quote lambda))
              (lambda (arg)
                (ev ev (car (cdr (cdr e)))
                    (lambda (k)
                      (if (= k (car (car (cdr e)))) arg (env k)))))
              ((ev ev (car e) env) (ev ev (car (cdr e)) env))))))
```

这是 SICP 风格的元循环实验。内层仅演示一元词法 lambda、应用、quote、自求值数字和一元原语。初始环境将原子原样返回。只给它传这个子集内的良构表达式，多参调用会忽略多余实参。它还不能完整解释包含自身在内的外层语言。

## 验证边界

- 外层提供单表达式 `lambda`、词法作用域、`if`、`quote` 与普通应用，0 为假。支持二元 `+ - * = cons` 及一元 `car cdr atom?`。`=` 用于比较原子，列表和闭包不做结构比较。没有 define、set!、完整 Scheme 数值体系或交互式 REPL。
- 文本入口每次读一个表达式，最多 256 个非 NUL ASCII 字符。名字用 1 至 6 个小写字母或问号。整数范围为 −100 到 2147483647，使用受检 i32 运算。更小的值留给内部标记。命令行只显示数字结果，错误标记为 −104。示例只做部分语法诊断。
- 树用 i64 路径，连续选择可能溢出。执行帧深度仍受解释器的 128 层限制。嵌套求值开销大，L2 示例显式提高到一百万步，文本适配器也用这个 L2 预算。通过 Array 长度触发编译期需求，不创建数组。负结果单独返回。
- 2026-12-23 在仓库根目录运行 `lake build` 通过。用 `--l2-steps 0 --heap-limit 0` 跑 L1 仍返回 42。L2 用 `--l2-steps 0 --check` 会因预算不足退出 1，提高到一百万步后检查通过，运行期堆配额为 0 时也返回 42。未绑定变量、错误实参数量、缺右括号和多余表达式均有拒绝用例。这里检验了示例执行，未证明求值器与 Scheme 语义的一般等价性。
