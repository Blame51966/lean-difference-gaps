# Integer Difference Constraints in Lean

When integer variables must move together, how large a gap can their weighted sum have? This Lean 4 project proves the exact worst-case gap and characterizes when the attainable sums form an arithmetic progression.

## 两个变量的例子

如果 $x,y$ 只能取 $0,1,2$，并且 $x=y$，那么 $x+y$ 只能取 $0,2,4$。两个变量必须一起变动，所以相邻可达值的间距为 $2$。

一般地，令每条有向边 $i\to j$ 表示整数差分约束 $x_i\le x_j+c_{ij}$。选任一可行向量，把取等号的边保留下来。由这些边组成的图中，同一强连通分量的变量必须一起变动。把每个分量上的权重相加，所得净权重绝对值的最大值，就是改变各变量上下限时能出现的最大相邻间距。对任意指定分量，都能构造只有两个可行向量的上下限，使两者的总分恰好相差该分量净权重的绝对值。

[完整数学证明与文献](proof.zh.md) · [Lean 源码](DifferenceGaps.lean)

## 本地复现

安装 [Lean 工具链管理器 Elan](https://github.com/leanprover/elan)，然后在仓库根目录运行以下命令。`lean-toolchain` 固定了 Lean 4.19.0，项目仅依赖标准库 `Std`。

```sh
lake build
lake env lean -DwarningAsError=true DifferenceGaps.lean
```

| Lean 定理 | 结果 |
| --- | --- |
| `uniform_adjacent_gap_iff` | 所有整数坐标盒上的精确相邻间距界 |
| `isolating_box` | 只含两个可行向量的取等构造 |
| `uniform_congruence_iff` | 投影值差的整除判据 |
| `uniform_step_iff` | 所有非空盒的投影具有给定等差公差的判据 |

## 研究状态

两条复现命令均已通过，源码含零 `sorry`，公理审计仅列出 Lean 标准公理。选题、定理推导、证明文档和 Lean 代码由 OpenAI Codex 生成，编译与公理审计在本机执行。数学结论的首创性尚待核查，项目尚未经同行评审。
