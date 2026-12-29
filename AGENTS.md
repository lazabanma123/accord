# Accord 项目协作

在仓库根目录工作。先读[项目入口](README.md)以及与任务相关的[架构](docs/architecture/README.md)、[语言手册](docs/language/README.md)或[数学库说明](docs/theory/README.md)。有本地工作笔记时，从 `docs_local/README.md` 查阅当前计划和对应的实验记录。公开源码可以独立构建。

`SHITalgebra` 只依赖数学模型所需的库。`Accord` 使用模型检查程序，编译器专用的连接证明放在 `Accord/Proof/`。修改 Lean 文件后在根目录运行 `lake build`。涉及 CLI 或 C11 时构建 `lake build accord`，根据[验证说明](Tests/README.md)复核正例、反例和最终输出。

语言行为、证明前提和实验边界随实现同步更新到相关文档，保留复现命令。日常计划和迭代过程留在本地。公开说明只引用随仓库分发的文件或明确声明的外部材料。
