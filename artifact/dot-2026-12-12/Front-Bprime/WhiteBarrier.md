# B′：有限支撑兰顿蚂蚁的最小尾部斜条带跨度正好是 10

这里的「跨度」是最大层减最小层。跨度 10 指 **11 个连续整数层**，不是 10 个。层为 `x+y`。结果在 Lean 4.36.0 下用内核计算核验，无需 Mathlib。

## 主结论

- `LangtonsAnt.WhiteBarrier.finite_support_strip_threshold q`：存在某个有限支撑初始状态、某个时间起点和一条宽度为 `q` 的斜条带，能包含从此以后的整条轨迹，当且仅当 `10 ≤ q`。全称下界不以轨迹最终周期、朝向或弹道性为前提；存在性上界由标准 104 步公路实现。
- `escapes_ten_levels`：任意有限支撑轨迹、任意起点时间、任意给定的 10 个连续层，其后总有一步在这些层外。没有声称永久离开。
- `ten_le_width`：任意 `ConsistentWord P w`，只要 `layer (wordDrift P w) = 0`，就有 `10 ≤ layerWidth P w`。这包括任一符号的非零对角漂移，不需要最小周期或预设漂移大小。`diagonal_width_threshold` 给出恰好达到这个下界的标准例子。
- `tight_extrema`、`tight_strip_axis`、`tight_boundary`：如果尾部困在跨度恰为 10 的斜条带中，上下边界都被任意晚地访问；边界到达轴为水平轴，在条带起点之后的边界访问均为白读，底层 W→N、顶层 E→S。

这排除了过去遗留的 span 4、6、8 三个分支，但并未分类跨度 10 的轨迹，也没有排除任意奇漂移或证明一般公路猜想。

## 为什么有限计算能证明无限时间

固定西边界 `X` 和下层 `B`，在相对坐标 `u=x−X`、`v=x+y−B` 下，只记录 `0≤u<n, 0≤v≤n` 的棋盘。有限支撑允许选取一个全白窗口，初始蚂蚁位于其西边。对同一条轨迹，轴奇偶不变量限定从西侧向内的所有入口：东行新相位的相对层在 `1…n`，且始终同奇偶。

内层检查器 `check` 按实际转向和翻色逐步模拟。越出层范围则该分支已经违反留在条带的前提；从西侧返回则必须落回已认证的棋盘掩码集合；向东穿透而仍在条带中或耗尽步数，检查一律失败。对每个掩码和每个同奇偶入口，均由 `decide +kernel` 证明检查成功。西边的未知历史可任意改变重入时间和重入高度，但不能改变窗口内的棋盘，因此任意多次重入都被覆盖。`Inv` 和 `inv_step` 把此封闭性接到仓库真实的 `step`、`run`；这不是对某个有限周期截止值的扫描。

| 跨度 n | 入口相对层 | 西侧掩码数（含全白） | 最长内部片段 | 核验步数合计 |
|---|---|---:|---:|---:|
| 6 | 1,3,5 | 8 | 28 | 96 |
| 6 | 2,4,6 | 119 | 59 | 3,186 |
| 8 | 1,3,5,7 | 269 | 70 | 7,402 |
| 8 | 2,4,6,8 | 5,080 | 101 | 190,051 |

将结论旋转半周得到西侧界。若始终留在跨度 8 的条带，横坐标双向有界，轨迹只能落在有限格子中，与仓库已有的 `escapes_finite_set` 冲突。跨度 9 时上下边界之一必为垂直到达；按边界转向条件，所有非初始访问都要读黑。这类格子在初始有限例外耗尽后不再被访问，于是归约到跨度 8。任意周期词的桥接使用原仓库的 `wordRealization` 和 `repeatWord_position`，不额外假定 `w` 在第 `P` 位以后已经周期化。

## 复核

将下列八个 Lean 文件放在仓库根目录，或把本目录作为额外 Lean 搜索路径。先构建仓库内两个指定依赖，再按顺序核验。建议单线程运行，不需要运行 SingleBlack 或全库大规模构建。

```sh
export LEAN_NUM_THREADS=1
lake build +PeriodicWordRealization +TwoCellDiagonalExtremal
for m in WhiteBarrier BP160WhiteBarrierSix BarrierTree BarrierEscape BarrierOdd \
         BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip; do
  lake env lean -M1536 -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean" || exit 1
done
python3 audit_barrier_masks.py
```

`BP160WhiteBarrierSix` 是独立轻量检查，单独核验时只需 `WhiteBarrier`、`+PeriodicWordRealization` 与 `+UnitDiagonalExtremal`。跨度 8 的证书按子树分段核验；本次单线程运行约 139 秒，非时间保证。各主定理的 `#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound` 的子集。附带的 Python 脚本独立重建和核对所有棋盘掩码，仅供审计，Lean 结论不依赖 Python 输出。
