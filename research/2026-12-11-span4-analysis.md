# 2026-12-11：span = 4 的全局 `x` 极值审查

本笔记审查命题：对所有正对角漂移 `(m,-m)` 的一致词，是否可无条件排除
`topLayer - botLayer = 4`。结论是**本轮没有证明 NoSpanFour，也没有发现完整的一致周期反例**。
特别是没有新建 `BP157SpanFourElimination.lean`：仓库已有的可用定理均在旧文件中，
把它们转手 re-export 会制造“新进展”的错觉。下面记录本轮针对建议的全局 `x`
最大值与 `stableRank = 0` 的精确分支审查，以及仍无法排除的局部几何。

## 1. 当前可以无条件使用的前提

设 `B = botLayer P w`、`T = topLayer P w`，并假设 `T-B=4`、`m>0`、
`wordDrift P w = diagDrift m`、`ConsistentWord P w`。周期内的相位只取 `i<P`。

- `BP88.branchB_span_four_Phi_two_values` 给出两值律
  `Phi(i) ∈ {B+1, B+3}`。它不依赖 `N-k=3`。
- `BP88.branchB_span_four_layer_inDir_cases` 给出五层/入向分类；`B+2` 仅有
  `(B+2,E)` 与 `(B+2,W)`，`B+1,B+3` 仅垂直到达，`B` 仅 `(B,W)`，`B+4`
  仅 `(B+4,E)`。
- 极端层刚性 (`TwoCellDiagonal.*Layer_phase_rigid_of_layer_zero`) 说明 `B`、`B+4`
  的相位都是白格，方向分别为 `W→N` 与 `E→S`。
- `BP156.no_residualGapThree` 已无条件排除 `N-k=3`，但不排除所有 `N-k≥4`
  情况中的 `span=4`。gap-four 只推出 `N-k≥4` 与周期下界，不推出跨度排除。
- 不能把 `BP116` 的 Branch 3B4 结论外推到一般情形：它还假设
  `ResidualGapThree` 且 `leftCount(E)=2`；整个这个 gap-three 子支已由 BP156 排空。

## 2. 全局 `x` 最大值给出的局部颜色限制

记 `X = max_{i<P} (wordPos w i).1`，并取 `i<P` 满足 `x_i=X`。每个相位的下一位置
也是周期相位（跨 seam 时其位置会按 `diagDrift m` 平移），因此不能无条件把
`x(nextPhase i)` 当作周期内 `X` 的比较对象；使用无限轨道或 `ContinuousPhasePath`
时必须把跨周期平移量显式算入，不能把 seam 当作 `x` 坐标保持不变。

在非 seam 的普通单步上，`x` 最大性只能立即排除那些向东离开的读色：

| 入层/方向 | 黑转向 | 白转向 | `x` 改变量 | 最大值允许的颜色 |
|---|---|---|---:|---|
| `B+1` 或 `B+3`, `N` | `N→W` | `N→E` | `-1` / `+1` | 黑 |
| `B+1` 或 `B+3`, `S` | `S→E` | `S→W` | `+1` / `-1` | 白 |
| `B+2`, `E` | `E→N` | `E→S` | `0` / `0` | 无限制 |
| `B+2`, `W` | `W→S` | `W→N` | `-1` / `+1` | 黑 |
| `B`, `W` | `W→S` | `W→N` | `0` / `0` | 两者都不被 `x` 最大性排除 |
| `B+4`, `E` | 不可能（极端层刚性） | `E→S` | — / `0` | 已由极端层刚性固定为白；这一步本身不增加 `x` |

表格只描述坐标单步。更重要的是，最大值相位可能在周期末端，周期下一相位对应
无穷轨道上的平移副本，坐标增加 `m`；因此表内“+1 与最大值冲突”只在确已选取
无 seam 的周期内代表元、或已在 unrolled path 中证明后继仍落在同一个比较窗口时成立。
这就是直接用 `List.range P` 的 `X_max` 不足以代替 unrolled 极值证明的第一处技术边界。

### `B+2,W` 的关键幸存分支

若一个最大 `x` 位置恰是 `(B+2,W)`，则白读 `W→N` 会保持 `x`，并到达
`(B+3,N)`；若这之后 `N` 白读 `N→E`，下一步增加 `x`，在相同 unrolled 最大值
窗口内会矛盾。但 `N` 黑读 `N→W` 时，`x` 减一，局部上完全合法。一般 span-four
分类没有排除此黑 `N→W`，且 gap-four 参数允许 `leftCount(N)≥1`。所以此极值论证至多
得到条件：“最大 `x` 的 `(B+2,W)` 白相位，其 `B+3,N` 后继必须黑”，并非矛盾。

若 `(B+2,W)` 本身黑，则 `W→S` 使 `x` 减一，也合法；这正是中间层可存在的
`W→S` gate。相对地，`(B+2,E)` 的黑/白读都不改变 `x`，故 `x` 最大值无法在
此处区分 `E→N` gate 与白 `E→S`。

因此，提示中的“取 B+2 的 rightmost cell”不等于“这个相位之后的所有访问都在
同一最大值界内”：在相邻层的 `N→W` 分支，轨迹会回落到 `x-1`，提供真实逃逸方向。

## 3. `stableRank = 0` 不能直接补上缺失的最大值信息

对一致词，stable-rank 颜色律保证每个 translation class 的 rank 0 相位为白。该事实
本身没有说明 rank 0 是该类中 `x` 最大的访问，也没有说明它处在周期内某条指定的
`ContinuousPhasePath` 上。`stableTime` 按相位时间与漂移 lift 排序；同一类的代表点
可以相差 `(q m,-q m)`，其 `x` 随 `q` 改变。要将 rank 0 和右端极值连接，至少还要证明：

1. 所选最大 `x` 的那个 translation class 中，最大 `x` 的访问恰好对应 rank 0，或能界定
   两者的 rank 次序；以及
2. 这个比较跨周期 seam 后仍处于同一个 lift/时间窗口；以及
3. rank-0 白格后强制的局部后继链不能经允许的黑 `N→W` 分支向左逃逸。

目前所查到的 `BP78B.rank_zero_white` 只给出第一种颜色结论，不给这些坐标/秩次序桥接。
不能把“每条 lane 有 rank-zero 白访问”改写成“每条 lane 的最右访问 rank 为零”，
两者并不等价。

## 4. 逐层最大值路径的剩余模式

只看一个 layer 的最大 `x`，而非全局最大值时，层外后继不受该层的最大值限制。
例如 `B+2` 上最右的白 `(B+2,W)` 正常走到 `B+3,N`，`x` 不变；即使接下来白
`N→E` 走到顶层，`x` 增一也只说明另一个 layer 的坐标更右，并不违反 `B+2` 的最大性。
同理，取 `B+1` 或 `B+3` 的最大值时，往 `B`、`B+2`、`B+4` 的转移都离开被比较集合。

对全局最大值，前述黑 `N→W` 是唯一特别显眼的中层回退候选；但它在 `B+1` 与 `B+3`
都可能出现，计数只由 `leftCount(N)` 控制。gap-four 下既无一般 `leftCount(N)=0`
假设，也没有已证的上界足以保证最大位置附近不存在这些回退。因此不是简单补一条
“最大值不能有某方向”就能结束。

## 5. 与已知精确分支的关系及当前缺口

已知两值势函数允许 `B+2,E` 与 `B+2,W` 两类细胞。对黑读，分别是 `E→N` 与
`W→S`；对白读，分别是 `E→S` 与 `W→N`。`leftCount(E)=leftCount(W)`，但没有条件
将其固定为 1。一般 gap-four/span-four 候选仍允许多个 gate 与黑 `N→W`，这会让跨层
最大值法遇到相邻类或回落链。

本轮未导出比下列已有结果更强的 Lean 定理：

- `BP112.branch3B4_two_sheet_Phi` 及其 gate 几何（仅 gap-three 的指定支）；
- `BP78B` 的 rank-zero 白色律、同类 rank 交替律；
- `BP156.no_residualGapThree` 与 `gap_four_unconditional_master`。

要真正完成 NoSpanFour，下一步需要一个新的桥接引理而非再证明二值势律：例如对
unrolled 路径证明“全局最大 `x` 的 `B+2` 访问不能在其右侧 lane 有 rank-zero 白访问”，
或证明由黑 `N→W` 构成的回退串必须在同类中出现连续 rank 冲突。当前没有证明此类命题，
也未构造一条满足全周期一致性和对角漂移的 span-four 轨迹。

## 6. 复核范围

本次被动检查：`BP78B_SpanFourColorParity.lean`、`BP112GapThreeBranch3BSpanFour.lean`、
`BP116GapThreeBranch3B4Kill.lean`、`BP156GapFourUnconditionalClosure.lean`、
`BP88GapTwoBranchBReduction.lean`、`BP75PotentialVariationLaw.lean` 及
`DriftRank.lean` 中 stable-time/rank 定义与定理。未改动被用户明确禁止碰触的
`BP156GapFourUnconditionalClosure.lean` 和 `S119CruxParityAndSpanSixEquiv.lean`；
未运行全库构建；本轮没有 Lean 文件需要编译。
