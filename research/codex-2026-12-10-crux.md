# Langton's Ant 奇数漂移与空泛性判定

日期：2026-12-10。范围：一致周期词的数学判定与研究路线；不增加 Lean 模块。

## 1. 判定摘要

**修订后的 Q1：奇数对角漂移是否可能？目前不能从所列结果判定。**

- `m = 1` 已由 `UnitDiagonal.consistentWord_not_unitDiagonal'` 对所有周期排除。
- 每个正偶数 `m = 2t` 都有一致词：标准词的 `t` 倍周期，`P = 104t`。原来的 `m <= 2`、`m = 2` 全称命题为假。
- 对 `m = 3` 和一般奇数 `m >= 3`，本次审查没有得到排除证明，也没有构造见证。不能把这两种失败中的任何一种写成另一种的证明。
- 我不主张“奇数词应该存在”，因此不给臆测的周期、层宽或搜索命中率。排除奇数漂移是合理的研究猜想，但所查证明链未完成这一结论；本报告也不声称它不可证明。
- `BP102.gap_three_unconditional` 有真实的、无限多个周期/漂移实例。其 `m = 3` 推论的前提是否可满足仍未知。
- `Structural*`、`CaseI*` 研究的主要是斜向漂移 `(b,-a)`，不是 `(m,-m)`。标准对角词不能为这些定理提供前提见证。
- 部分斜向族确实整族为空，而且比文件中的长势函数证明简单得多：直接用漂移奇偶性即可。详见第 6 节。

**研究决策：停止按模块数推进的汇总、常数改写和辅助状态见证扩张；保留已经证明的排除工具，把新增工作集中在一个明确的全局一致性障碍上。** 空类排除本来就是分类证明的一部分；问题在于当前没有把这些局部排除接成覆盖所有非标准词的论证。

## 2. 对象必须先归一化

[`ConsistentWord`](/root/langtonsant/PeriodicWordCore.lean:71) 只要求：

1. 第 `P` 步朝向恢复为 north；
2. `wordDrift P w` 非零；
3. 每个 `i < P` 的读色等于 `priorPhases` 长度的奇偶性。

它不约束 `w` 在 `P` 之后的值。所有“最小周期”“根”“倍周期”的讨论应对 `u := repeatWord P w` 进行，不能暗加 `ReadPeriod P w`。

已有合法接口：`ConsistentWord.congr`、`repeatWord_prefix`、`repeatWord_trace`、`repeatWord_drift` 和 `RootWord.repeatWord_period`。它们保持有限前缀、该前缀的几何轨迹与一致性，同时产生真正周期的读序列。

[`certifiedColor`](/root/langtonsant/StandardHighway.lean:47) 是 104 位字面量的重复；`stdHighwaySE` 是它的 phase-7 平移。这是同一循环词的不同相位，不是同一个函数。phase-9 也不是新的循环轨道。phase-0 漂移为 `(-2,-2)`，不能直接充当 `diagDrift 2` 的见证。

### 已存在的全部偶数漂移链

1. `TwoCellDiagonal.stdHighwaySE_consistent` 与 `stdHighwaySE_drift`。
2. `RootWord.stdHighwaySE_period`。
3. `RootWord.power_word`，其证明使用 `heading_mul`、`consistent_of_heading`、`drift_mul`。
4. `B147.stdHighwaySE_pow_consistent` 与 `B147.stdHighwaySE_pow_drift` 已经封装最终结果：

```lean
-- 已有结果的类型；不是新研究假设。
ConsistentWord (104 * t) TwoCellDiagonal.stdHighwaySE
wordDrift (104 * t) TwoCellDiagonal.stdHighwaySE = diagDrift (2 * t)
```

第一式要求 `0 < t`。见 [`RootWord.power_word`](/root/langtonsant/RootWord.lean:315) 与 [`B147` 的两条定理](/root/langtonsant/scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean:138)。

因此，“只发现一个词”只能表述为“已知见证来自一个循环词及其重复”；既不能表述为一个 `Nat -> Bool` 函数，也不能表述为只存在一个完整周期漂移。

## 3. 必要条件的推导，以及它们为何尚未排除奇数

以下记 `N = northCount`、`k = windingNumber`、`g = wordGrowth`、`d = N-k`、`B = botLayer`、`T = topLayer`、`s = T-B`。`k` 和差值公式按整数理解。

### 3.1 逐点颜色律是全局固定点约束

对正对角漂移，两个相位属于同一平移类当且仅当它们的 `x+y` 相同且 `x mod m` 相同。在同一类内，稳定次序为 `x` 降序，再按时间索引升序；设 `rho_i` 是该次序下的零基秩，则

```text
w i = true  iff  rho_i is odd,       i < P.
```

精确接口依次为：

- `DiagonalMultipleLanes.sameClass_diagDrift_iff`；
- `Drift.mem_priorPhases_iff_stableTime`；
- `Drift.consistentWord_stableRank_color`；
- `S57.class_color_alternates`；
- `S57.class_rank_zero_white`。

其中 `stableRank` 本身就是 `priorPhases.length`。在给定朝向恢复和指定非零漂移后，所有相位的颜色律就是剩余的一致性条件。仅说“颜色律等价于一致性”而省掉这两个几何条件是不完整的。

关键困难是：`w` 决定位置、位置决定平移类和稳定秩、稳定秩又必须决定同一个 `w`。独立填写各层的计数或端口表并没有解这个固定点问题。按时间构造时，后来的高 `x` 访问还可能排在已有相位的稳定秩之前。

来源：[`DriftRank`](/root/langtonsant/DriftRank.lean:200)、[`S57`](/root/langtonsant/scratch-codex/persist-b/S57SpanSixElimination.lean:122)。

### 3.2 两种奇偶性不能混用

`ConsistentWord.drift_sum_even` 给出 `(drift.x + drift.y) % 2 = 0`。

- 在 `(m,-m)` 上，它成为 `0 % 2 = 0`，对 `m` 的奇偶没有信息。
- 在 `(b,-a)` 上，它给出 `a % 2 = b % 2`，能够立刻删除许多斜向参数族。

真正约束对角参数的是 [`S49.four_mul_northCount_add_two_mul_m`](/root/langtonsant/scratch-codex/persist-b/S49LayerLowerBound.lean:80)：

```text
P = 4N + 2m.
P % 4 = 0  iff  m % 2 = 0.
P % 4 = 2  iff  m % 2 = 1.
```

后一组等价式已在本次 `lean --stdin` 核验中通过。要再得到 `m` 偶数，必须另外证明 `P % 4 = 0`；用该等价式把目标改写成周期整除性并没有完成证明。

### 3.3 层宽、层计数与端口骨架

由极值层刚性，底层相位为白色 `W -> N`，顶层相位为白色 `E -> S`；两端层均为奇数。于是 `s` 为偶数。已有强化给出：

```text
4 <= s,
1 <= bottomPhaseCount <= m,
1 <= topPhaseCount <= m.
```

设 `U_l` 是从层 `l` 向上离开的次数，则零横向漂移下：

```text
downDepartures(l+1) = U_l,
layerCount(l) = U_l + U_(l-1),
U_l > 0                       for B <= l < T,
sum_(l odd) U_l = N,
sum_(l even) U_l = N + m.
```

这些是层计数骨架，不是每层端口的完整实现证书。来源为 `S42.botPhases_length_le_m` / `topPhases_length_le_m`，`S46Struct.crossing_balance` / `layerCount_telescope`，`S49` 和 `S50EvenLayerBudget`。

`BP74.Phi = layer + offset(inDir)`，其中 `offset(S,E,W,N) = (0,-1,1,0)`。`BP75.Phi_step_delta` 精确说明：黑色 `E -> N` 使势增加 2，黑色 `W -> S` 使势减少 2，其余转移不变。因而

```text
leftCount(E) = leftCount(W),
leftCount(E) + leftCount(N) = d,
s <= 2*leftCount(E) + 2.
```

加上后续 `BP107` 的 `leftCount(N) >= 1`，`S68.span_le_two_mul_north_sub_winding` 给出更强的 `s <= 2d`。`S81.s81_layer_window_structure` 的 `L=s+1` 形式是 `5 <= L` 且 `2L+2m <= P+2`。

**这些都是以 `P,N,d` 为容量的下界/上界，没有把 `m` 限制到偶数或有界常数。**

### 3.4 绕数与周期

`BP70.kirchhoff_net_flow` 和 `totalRight_sub_totalLeft_eq_four_mul_winding`，配合 `BP71`，给出

```text
R + L = P,
R - L = 4k,
R = 2N + m + 2k,
L = 2N + m - 2k,
k >= 0,
g = 4k,
R % 2 = L % 2 = m % 2.
```

`BP73.two_mul_m_le_wordGrowth` 进一步给出 `2m <= g`，故 `k >= ceil(m/2)`。两个奇数转弯总数的差完全可以是 4 的倍数；这里没有奇数漂移矛盾。

间隙排除链得到 `d >= 3`，于是

```text
P = g + 2m + 4d >= 4m + 12,
m odd  =>  P >= 4m + 14.
```

在 `m=3` 时为 `P>=26`、`k>=2`、`N>=5`、`g>=8`。`S66.diagonal_m3_complete_package` 是这些必要条件的打包，不是存在性，也不是不可能性。

### 3.5 不能提升为一般等式的残余分支

[`S82.s82_residual_iff_period_identity`](/root/langtonsant/scratch-codex/persist-b/S82SpanSixExistenceAttack.lean:164) 的精确含义是，在一致对角词前提下：

```text
ResidualGapThree  iff  d=3  iff  P=g+2m+12=4k+2m+12.
```

`S71` 与 `S82.s82_residual_forces_span_six` 进一步把这个残余限制到 `s=6`。反向 `s=6 -> d=3` 未证明，且 `S82.s82_span_six_existence_decomposes` 明确保留 `d>=4` 的 span-6 分支。

一般恒等式是 [`S82Struct.s82_period_offset_identity`](/root/langtonsant/scratch-codex/persist-b/S82ResidualGapThreeSpanSixStructure.lean:180)：`P=g+2m+4d`。标准词是 `N=25,k=3,d=22`，所以 `104=12+4+88`，绝不是 `12+4+12`。

### 3.6 奇数参数在汇总层面并不矛盾

例如以下**纯计数赋值，不是一致词见证**：

```text
m=3, P=106, N=25, k=3, g=12, d=22, B=-1, T=9, s=10.
bottomPhaseCount=topPhaseCount=2.
left counts  (N,E,S,W) = (11,11,14,11).
right counts (N,E,S,W) = (14,17,14,14).
U_(B..T-1) = [2,7,6,7,6,6,6,6,5,2].
```

它满足上面列出的周期、绕数、转移流、两种转弯奇偶、层计数正性、极值容量和层宽数值界：奇数层上行和为 25，偶数层上行和为 28，`R=59,L=47`。它未实现逐点颜色律，也未实现所有层端口时序约束。

这个赋值只反驳“上述汇总算术已经排除奇数”的论证。它不证明完整引理系统独立于奇数排除，更不预测一个 `P=106` 的实际 highway。

## 4. 精确的 Lean 依赖计划

### 4.1 已闭合的间隙链，不应再包装成新进展

以下是结果依赖顺序，不是声称每条相邻项均为直接 import：

1. `Drift.consistentWord_stableRank_color`、极值层刚性、`S49.diagonal_span_ge_four`。
2. `BP70.kirchhoff_net_flow`、`BP70.totalRight_sub_totalLeft_eq_four_mul_winding`。
3. `BP71.windingNumber_nonneg`、`BP71.wordGrowth_eq_four_mul_natAbs_winding`、`BP73.ceil_half_m_le_windingNumber`。
4. `BP74.windingNumber_lt_northCount` 排除 `d=0`；`BP75.Phi_step_delta`、`span_le_two_mul_leftEast_add_two`、`leftCount_east_add_leftCount_north_eq_north_sub_winding` 提供几何骨架。
5. `BP83.near_extremal_false`、`BP83.strict_gap_two` 排除 `d=1`。这里的 `BP83` 指 [`BP83C0SingletonKill.lean`](/root/langtonsant/scratch-codex/persist-bprime/BP83C0SingletonKill.lean)。
6. `BP85GapThree.gap_two_leftCount_dichotomy`、`gap_two_eight_class_census`、`gap_two_span_in_four_six` 列出 `d=2` 分支。
7. `BP87.branchA_Phi_two_values`、`branchA_top_level_case_split`；`BP89.branchB_false`；`S63.gap_two_forces_branchA` / `span_ge_six_forces_gap_three`；`S64.gap_two_branchA_geometry`。
8. `BP99.gap_two_exact_two_residual_dichotomy`；`BP98.branchA_white_C0_false` 经 `BP101.no_residualWhiteC0_of_gap_two` 排除第一残余；`BP92.branchA_black_succ_false` 排除第二残余。
9. `BP101.gap_three_of_black_succ_impossible` + `BP102.no_residualBlackSucc_of_gap_two` -> `BP102.gap_three_unconditional`。数值周期结论使用 `BP85GapThree.gap_three_package`。
10. `S65`、`S66.diagonal_gap_three_voltage_master`、`S81.s81_layer_period_lower_bound` 是后续组合。`S68` 增强层宽；`S71`/`S82` 再限制 `d=3` 的残余。

`S57.class_rank_zero_white` 解释黑色零秩相位为何矛盾；它并没有宣称每个奇数漂移都必然产生这样的相位。最后这个“必然产生”的全局几何环节正是缺失内容，不能省略。

### 4.2 对奇数漂移，已经有的归约链

1. 用 `ConsistentWord.congr` 将 `w` 换成 `u=repeatWord P w`，用 `repeatWord_drift` 转移漂移。
2. `RootWord.exists_least_read_period`、`LeastReadPeriod.dvd`。
3. `RootWord.period_heading` -> `root_word` -> `root_word_diagonal`；库中 `least_root_diagonal` 已经把这段流程打包。
4. `RootWord.odd_drift_root`：奇数完整漂移的根漂移仍为奇数，并且至少为 3；这里调用单位对角漂移排除。
5. `RootWord.prime_drift_least`：特别地，若 `m=3`，`P` 本身就是 `repeatWord P w` 的最小正读周期。本次已用 stdin 核验该特化。

因此，一般奇数漂移存在问题可归约为**最小读周期的一致词是否可能有奇数漂移至少 3**。根的大小可以是合数；排除 `m=3` 不会自动排除 `m=5,7,9,...`。也不能仅因 `3` 整除某个漂移就强行提取三分之一读周期。

### 4.3 必须新增的数学内容，不能冒充现有链的末端

若要完成奇数排除，至少需要一个真正的新结果，例如下面的 primitive 版本：

```lean
-- 尚未证明的目标类型；不是仓库已有定理。
forall (q r : Nat) (u : Nat -> Bool),
  ConsistentWord q u ->
  RootWord.LeastReadPeriod q u ->
  wordDrift q u = diagDrift r ->
  r % 2 = 0
```

证明该目标后，第 4.2 节的根归约就能排除所有奇数完整漂移。把它换成 `P % 4 = 0`、黑色读数偶数或相应同义命题，不是证明进展。

合理的研究输入是带平移量的、保留稳定时间次序的跨层访问/配对结构，而不是再求一个计数恒等式。若尝试“相邻 lane 标签交替，所以环长必须偶数”，必须先证明该标签在所有访问、所有内部层以及 seam 上良定义并确实翻转；S57 的类内交替不能直接替代相邻类之间的翻转规律。本次没有这样的定理，也没有声称这条路线必能成功。

### 4.4 一个容易忽略的倍周期障碍

[`S82Struct.SpanSixSmallDriftOpen`](/root/langtonsant/scratch-codex/persist-b/S82ResidualGapThreeSpanSixStructure.lean:111) 按源码说的是**所有** span-6 一致对角词都满足 `m<=2`，而不只是 `ResidualGapThree`。

对任何一致对角词取正倍周期，沿 `x+y` 的层集合不变：`repeatWord_pos_blocks` 中新增的位移是对角向量，层增量为零。因此 span 不变、漂移乘以倍数。

所以从数学上：

```text
SpanSixSmallDriftOpen  iff  不存在任何 span-6 一致对角词。
```

证明方向：若存在 span-6 词，取三倍周期，得到 `m'=3m>=3`，立即违反 `m'<=2`；反向显然。

这是纸面推论，未在此次审查中新增 Lean 证明。可核验的形式化依赖计划是：

1. 新建辅助结论 `span_of_positive_power`：由 `repeatWord_pos_blocks`、`layer_diagDrift` 证明正倍周期的 top/bottom 均不变。
2. 已有 `RootWord.power_word` 提供倍周期的一致性及漂移。
3. 得到上述等价式。

因此不能把这个 `m<=2` 命题当成比 span-6 全排除明显便宜的预处理。如果前提还带 `d=3`，上述反证不适用，因为倍周期会把 `d` 也乘以倍数。必须保留这个区别。

## 5. 搜索究竟没有回答什么

所查 [`bp142_span_six_strong_prune.py`](/root/langtonsant/scratch-codex/persist-bprime/bp142_span_six_strong_prune.py:573) 的扩展循环明确是 `for m in (1, 2)`，窗口 span 固定为 6。

- `m=1` 整支早已被单位对角定理排除。继续搜索只能作为算法负例测试，不是新的排除证据。
- `m=2` 是偶数。该支没有 span-6 命中，不能支持一般奇数漂移排除。
- 该脚本根本没有搜索 `m=3`；也没有覆盖 span 为 4、8、10 或更大的奇数漂移候选。
- 即使另一个脚本完成了 `m=3,span=6,P<=82`，仍然只是固定层宽和有界周期，不是所有奇数漂移。
- 仅使用委托方所报“全部偶数 `P<=26` 已穷尽”的计算证据，`m=3` 候选的下一未排除周期是 30，因为必须 `P=2 mod 4`。这是证据条件下的下界，不是存在预测；本次没有重跑该穷举。
- 仓库另有 [`BP103M3HighwayWitness`](/root/langtonsant/scratch-codex/persist-bprime/BP103M3HighwayWitness.lean:20)，其说明记录专门的 `m=3` 搜索已经覆盖到 `P=30` 且零命中；若另外接受这份计算记录，下一个未覆盖周期应为 34。该文件实际定理只有标准 `m=2` 见证、算术检查和条件下界，没有 `m=3` 见证或 kernel 穷举排除证明。本次未复跑其搜索，不能把文件名或说明升级成证明。
- `m=3` 的 kernel 结论仍至少是 `P>=26`。若 `s!=6`，已有 `S71.s71_span_ne_six_forces_gap_four` 给出更强 `P>=30`；若 `d=3`，才进入 `s=6`、`P=4k+18` 的残余等式。

P6 的未来 `v` 上界与稳定秩固定逻辑，在本次静态审查中没有发现足以解释零命中的数学错误。不能为了满足“哪里搜错了”的问法编造剪枝错误。真正明确的问题是**搜索范围与所声称问题不同**。

两处验证/说明仍应收紧：

1. 新剪枝幸存集是旧剪枝幸存集的子集，并不能证明无误杀；两个集合都没有一致词时更不能验证完整性。正例前缀测试是有用的回归测试，不能替代所有剪枝的形式化完备性证明。
2. 脚本命中消息声称任意 span-6 命中都会反驳 `BottomSheetDisplacement`。这个推论不成立：扫描也包含 `d>=4` 分支，而该位移命题用于特定 `d=3` 底层分支。必须先验证命中满足该位移命题的全部前提。

“104 个相位的 span 属于 `{9,10,11,13}`”也不能原样作为正 `diagDrift` 的层宽资料。对满足 `wordDrift=diagDrift m` 的一致词，`x+y` 的 span 必须为偶数。这里的 phase-7、phase-9 见证都是 span 10；把其余朝向下的 `x+y` 宽度混入会破坏比较的定义。

## 6. Q2 空泛性判定表

记号：(a) 完整前提已被实际一致词满足；(b) 完整前提已被证明为空；(c) 尚未判定。题目原来的 (b) 允许“相信为空”；本表采用更强、可核验的 (b)，不把猜想升级成事实。

| 结果/子族 | 判定 | 准确含义 |
| --- | --- | --- |
| `BP102.gap_three_unconditional` 的 `d>=3`、`4m+12<=P` | (a) | 每个正偶数 `m=2t` 都有 `P=104t` 见证；界真实，但这些见证远未取等。 |
| `BP102` 的奇数强化、`m=3 -> 26<=P` | (c) | 奇数前提尚无见证，也未被所列链排除；不能凭 `m=2` 见证宣称该分支非空。 |
| `Structural65` 的 `b` 偶数分支 | (b) | `a mod 2b=1` 使 `a` 奇，而 `b` 偶；与 `drift_sum_even` 矛盾。 |
| `Structural65` 的 `b` 奇数分支 | (c) | 奇偶障碍消失，但 `witness_b5/b7` 只给势函数状态和数值，不给一致词。 |
| `Structural72LowerHalfNearB` | (b) | `a mod 2b=b-1` 强制 `a-b` 奇；源码 Honesty notes 已明确承认。 |
| 同名编号的 `Structural72LowerHalfR3Step2` | (c)，其中 `b` 偶数为 (b) | 这是另一文件：`a=2b+3`，只在 `b` 奇数时通过漂移奇偶性；参数见证仍不是词见证。 |
| `Structural74LowerHalfR2Linear` 的主族 | (b) | 主定理要求 `b` 奇、`a=2b+2` 偶，整条族为空；所有列出的 `(12,5),(16,7),...` 都如此。 |
| `CaseI*` 的 word-level 无限族主张 | 混合 (b)/(c)，没有本次确认的 (a) | 下面列出整族奇偶排除；其余参数通过奇偶筛选也不等于存在一致词。 |
| span-6，`m=1` | (b) | 单位对角漂移全局排除，与搜索周期上界无关。 |
| span-6，`m=2` 或一般 `m` | (c) | 标准词及其倍周期的 span 仍为 10，不能作为 span-6 前提见证。有限搜索不决定一般存在性。 |
| `S57/S63/S66/S81` 中只有一般对角前提的结论 | (a) | 标准偶数漂移族适用；加了残余、span=6、特定 gate 等前提的子结论必须单独判定。 |

### CaseI 的明确奇偶筛除

按 [`CaseI74TwelveFamilyMaster`](/root/langtonsant/scratch-codex/persist-d/CaseI74TwelveFamilyMaster.lean:8) 的参数定义：

- Fam1：`a=2b-1`，只可能 `b` 奇；所有偶数 `b` 词前提为空。
- Fam2、Fam4、Fam5、Fam7 至 Fam12：`a-b=t`，只可能 `t` 偶。
- **Fam3：`a=5k+2,b=3k+1`，故 `a-b=2k+1`，整族为空。**
- **Fam6：`a=5k+3,b=3k+2`，仍为 `a-b=2k+1`，整族为空。**
- 后来的 `(ct-1,(c-1)t-1)` ladder 同样只有 `t` 偶数通过漂移奇偶性。

例如 [`CaseI93`](/root/langtonsant/scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean:47) 的局部见证是 `t=5,L=123,c=true`，对应 `a=44,b=39`。该局部转移确实成立；但 `(39,-44)` 的漂移坐标和为奇数，不可能属于任何 `ConsistentWord`。`CaseI94` 的另一个 `t=5` 局部状态有同样问题。

这不否定局部状态定理，只否定把局部状态见证称作该 highway 族的非空见证。`t=4` 通过奇偶性也仍不足以构造 highway。

必须使用四级见证标记：参数存在、局部状态存在、几何闭合词存在、完整 `ConsistentWord` 存在。[`research/CAMPAIGN_STATE.md`](/root/langtonsant/research/CAMPAIGN_STATE.md) 中的 class inhabitation 统计只能保留在它实际证明的那一级；不能移到最后一级。

## 7. 论文应保留、降级和删除什么

1. **保留 BP102 的完整数学结论。** 正偶数漂移族使其前提非空；排除低间隙候选本身也是分类工具。不要因为只知道标准循环轨道就宣称所有全称界无内容。
2. 将 `m=3` 的 `26<=P` 降为“对假想奇数漂移词的必要条件”。不写成新型 highway 的参数定理，不把较小数值阈值当作接近存在性或完整分类的证据。
3. 从主结果中删除奇偶性已排空族的“highway 深度改善”“无限 highway 家族”“非空”宣传。可保留一个漂移奇偶筛选命题，以及有独立意义的抽象 level-walk 势函数结果。
4. 对 parity-compatible 的斜向族，明确写成条件排除/深度下界，存在性未解决。删除仅由 `(a,b)` 或 `(t,L,c)` 见证推出的 word-level non-vacuity。
5. 删除没有取等词或最优性证明支持的“sharp”“strongest true uniform constant”。尤其 [`S81`](/root/langtonsant/scratch-codex/persist-b/S81LayerTablePeriodLowerBound.lean:125) 把 `c=12` 称为最强真常数，定理本身没有证明最优性。已知标准倍周期族上 `P-4m=96t`，不能证明 12 最优。
6. 合并反复 re-export 的 master、同义算术包装、闭数值 sanity checks；它们可以留在代码依赖中，但不按独立数学进展计数。
7. span-6 结果写作“未判定分支的必要条件与有界排除实验”。不能写 `span=6` 等价于 `ResidualGapThree`，不能让标准 span-10 词替更窄分支作非空证书。
8. 不删除已有 `.lean` 证明。修改论文中的语义分类即可；局部障碍即使最终排空，也可能是正确分类证明的组成部分。

## 8. 哪一个新定理最有价值，以及下一步怎么做

### 若只能选择一个覆盖全局的目标

选择已有定义 [`ConsistentWordsAreStandard`](/root/langtonsant/PeriodicWordReduction.lean:8) 的证明，等价地选择其“最小读周期词只能是标准 104 循环词”的版本。

这会把目前散落的排除条件提升为完整分类：正对角完整漂移为 `2t`，奇数分支和所有非对角族被真正排除，同时通过已有 `periodicIsStandard_iff_consistentWordsAreStandard` 得到周期尾分类。**它仍不解决所有有限初态最终进入周期尾的问题；ballistic 那一侧仍然需要证明。**

这不是声称该定理已接近完成。所缺的是覆盖性：任何非标准最小周期一致词都必须落入一个已被排除的结构分支。当前引理链没有这个桥；增加相似计数界不自动给出它。

如果“把空泛变成实质”严格指使前提非空，则不存在一个能把本表所有族一起变成非空的新定理：有些族已证明为空，且 diagonal、Case I、Case II 的参数条件互不相容。那种目标必须是**一个完整、非标准、primitive 的 `ConsistentWord` 见证**，并注明它具体满足哪条族的全部前提；它将反驳标准词分类，而不是给旧摘要补一个普通 sanity check。不能用辅助状态见证替代。

### 可执行的收敛计划

1. **先冻结论文口径和研究验收条件。** 每项新增结果必须回答一个完整 word-level 存在/排除问题，或给出严格缩小该问题的非同义归约。停止仅凭编译成功、axiom 行数和一个无关标准词就验收研究进展。
2. **利用现有根归约，不重做根理论。** 对奇数漂移，从 primitive odd `r>=3` 入手。若只做 `m=3`，明确它是第一子问题，不能宣称推广到所有奇数。尝试跨 lane 的有序配对不变量时，必须把 seam 与不同周期副本的稳定时间一起保留。
3. **若继续 span-6 线，只接受一个明确出口。** 证明 `NoSpanSix`，或给完整 span-6 一致词；也可只关闭 `ResidualGapThree`，但必须准确承认后者更弱。`NoSpanSix` 经 `S82.s82_residual_forces_span_six` 得到 `not ResidualGapThree`，再由 `BP103.gap_four_of_no_residual` 给无条件 gap-four。这条链有具体终点，但仍不排除全部奇数漂移。
4. **不把有限宽度自动当成有限状态。** 层数固定不限制访问次数、稳定秩或跨 seam 的未配对访问。若用有限状态机/穷举完成无限周期排除，先给出状态压缩的完备性定理及实际有限界；否则只是扩大实验包络。
5. **暂停斜向族的机械扩展。** 先做参数奇偶筛选；对幸存族，仅在它接入全局分类覆盖，或确有完整词见证/具体排除目标时恢复。局部状态自动生成和独立审核可以保留为工具工作，不作为 highway 新发现。

最终判定：当前没有充分理由把所有工作扔掉，也没有理由继续以相同方式扩张。**必须舍弃的是“模块数量代表解决程度”的验收方式。奇数漂移的缺口是全局一致性，不是最后一行 `omega`。**

## 9. 本次核验的范围

- 只创建本文件；未修改或创建任何 `.lean`，未运行 `lake build`，未输出新的 `.olean`。
- 阅读了定义、指定 BP/S 模块的相关证明与接口、两种 S82、两个 Structural72、Structural65/74、CaseI 汇总及局部见证、campaign state 的相关记录、指定搜索脚本。
- 两组修正后的 stdin 检查均以 `lean -M1536 -DwarningAsError=true --stdin` 返回 0。
- 第一组检查六项短推论：全部正偶数漂移、单位漂移排除、对角周期奇偶等价、`m=3` 最小读周期、Structural74 主族为空、Structural72 near-b 族为空；另打印 `BP102.gap_three_unconditional` 的 axioms。
- 第二组检查五项短推论：斜向同奇偶、Structural65 偶数 b 分支为空、CaseI Fam3/Fam6 整族为空、Fam17 奇数 t 分支为空。
- 最终输出中的依赖仅为标准 `[propext, Quot.sound]`，或再加 `Classical.choice`；没有 `sorryAx`、`Lean.ofReduceBool` 或自定义 axiom。初次草稿的 elaboration 错误已修正后整组重跑，失败草稿不计入结论。
- 这是对短组合证明及已安装依赖的检查，不是重新从源构建全部 246 个模块，也不是重新认证所有历史搜索数据。

奇偶排除的可重放核心如下；它不需要任何 Structural/CaseI 的长证明：

```lean
import RootWord
open LangtonsAnt

theorem oblique_same_parity {a b : Int} {P : Nat} {w : Nat -> Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (b, -a)) :
    a % 2 = b % 2 := by
  have hp := h.drift_sum_even
  rw [hd] at hp
  dsimp at hp
  omega

theorem structural74_empty {b : Int} {P : Nat} {w : Nat -> Bool}
    (hb : b % 2 = 1) (h : ConsistentWord P w)
    (hd : wordDrift P w = (b, -(2 * b + 2))) : False := by
  have hp := oblique_same_parity h hd
  omega

theorem caseI3_empty {k : Int} {P : Nat} {w : Nat -> Bool}
    (h : ConsistentWord P w)
    (hd : wordDrift P w = (3 * k + 1, -(5 * k + 2))) : False := by
  have hp := oblique_same_parity h hd
  omega
```
