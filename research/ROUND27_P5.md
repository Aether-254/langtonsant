# ROUND27 P5 — rank-1 revisit corridor: word-level parity descent (Front C)

## 1. 交付物

- **Lean 模块**：`scratch-codex/persist-c/Round137RankUsedWordDescent.lean`
- **报告**：`research/ROUND27_P5.md`（本文件）
- **行数**：416 行
- **md5（前后一致）**：`66452e22880f88e1fc7727c02be25352`
  - 编译前 `66452e22880f88e1fc7727c02be25352`
  - 编译后 `66452e22880f88e1fc7727c02be25352`（源文件在编译期间未改变）
- **编译命令**（未跑 `lake build`，未触碰 `SingleBlackEarly` / `SingleBlackFull`，`-M1536` 硬上限）：

```
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
cd /root/langtonsant/scratch-codex/persist-c
md5sum Round137RankUsedWordDescent.lean
/usr/local/bin/lean -M1536 -DwarningAsError=true -o Round137RankUsedWordDescent.olean Round137RankUsedWordDescent.lean 2>&1 | tee Round137RankUsedWordDescent.lean.log
md5sum Round137RankUsedWordDescent.lean
```

- **EXIT**：`0`
- **wall**：`1.251 s`（`-M1536 -DwarningAsError=true`，`/usr/local/bin/lean` 全局 2-slot flock 下串行执行）
- **error lines**：`0`；**warning lines**：`0`（`-DwarningAsError=true` 下任何 warning 都会失败）

## 2. 判词（一句话可引用）

> 在秩 1（单环）窗口里，重访一条无向边永远是**同一方向**的再次穿越，且两次穿越发生在**同奇偶（偶间隔）**的时刻——这就是字层级"周期 2 来回"的精确形式；它把任何包络反例钉死在 `rUsedUpTo = 1 ∧ revisitCount ≥ 2 ∧ N ≥ 8` 走廊里，并额外要求某条有向弧被**偶间隔地两次穿越**，但尚不足以把 `revisitCount ≤ 1` 关死。

## 3. 做了什么（对应 brief 的 (a) 与 (c)）

Round 136 已把无条件秩-1 包络 `rUsedUpTo s N ≤ 1 → undMult s N u v ≤ 2` 归约到唯一缺项
`r136_unicyclic_revisit_le_one_open : ∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`，
并证出**核障碍**：任何反例被逼入走廊 `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N`。

本 lane **未**回到已退休的有限窗口枚举路线（文件里没有任何 `rUsedUpTo ≤ 3` 的窗口枚举义务），而是做纯字层级工作：

**(a) 字层级周期-2 奇偶引理**（`r137_dir_horizontal_toggle`、`r137_dir_horizontal_of_sub`、`r137_same_pos_even_sep`）：

- 蚂蚁每步都转 90°，所以运动轴（水平/竖直）每步翻转：
  `(run s (n+1)).dir.horizontal = !(run s n).dir.horizontal`。
- 轴在时刻 `t1 + d` 只由 `d` 的奇偶决定。
- **同格两次 ⇒ 偶间隔**：`(run s t1).pos = (run s t2).pos ⟹ (t2 - t1) % 2 = 0`
  （同格 ⇒ 同轴 ⇒ 同奇偶）。这是"奇偶决定位置 mod 2"的形式化。
- 推论：同一条有向弧两次穿越 ⇒ 偶间隔（`r137_same_arc_even_sep`）。
- 无向重访 = 同向重访（`r137_same_edge_implies_same_arc`，用 `Round64.no_reverse_arc`），
  于是**任何无向重访都是同向 + 偶间隔**（`r137_edge_revisit_even_sep`）。

**(c) 走廊的核级锐化**：

- `r137_rank_one_counterexample_obstruction_sharpened`：在 Round 136 三连支上追加
  `3 ≤ undMult s N u v` 这一显式必要条件。
- `r137_counterexample_repeat_arc_even_sep`：任何 `undMult ≥ 3` 的边（即任何包络反例）必被
  同方向两次穿越，且这两次穿越的时刻同奇偶（偶间隔）。这是 (c) 要求的额外必要条件。

**单环恒等式**（`r137_rank_one_EupTo_eq_VupTo`、`r137_rank_one_revisit_eq_excess`）：
秩 1 时 `EupTo = VupTo`（单环连通图 Euler 关系），且 `revisitCount = N - VupTo`（三步守恒）。

## 4. 诚实的负面（未闭合）

- **无条件秩-1 包络仍 OPEN**：`r137_rank_one_envelope_unconditional_open`（bare `Prop`，从未断言）。
- **归约后的单环重访命题仍 OPEN**：`r137_unicyclic_revisit_le_one_open`
  （与 `r136_unicyclic_revisit_le_one_open` 等价，bare `Prop`，从未断言）。
- 本 lane 的奇偶/同向不变量是反例必须满足的**必要条件**，是"锐化搜索目标"，不是"闭包"。

## 5. 无条件 vs 条件切分

**无条件（∀，无额外前提）**：`r137_dir_horizontal_toggle`、`r137_dir_horizontal_of_sub`、
`r137_same_pos_even_sep`、`r137_same_arc_even_sep`、`r137_same_edge_implies_same_arc`、
`r137_edge_revisit_even_sep`、`r137_exists_two_of_two_le_length`。

**条件（显式假设，已标注）**：
`r137_rank_one_EupTo_eq_VupTo`、`r137_rank_one_revisit_eq_excess`（前提 `rUsedUpTo = 1`）；
`r137_rank_one_counterexample_obstruction_sharpened`（前提 `¬ undMult ≤ 2`、`rUsedUpTo ≤ 1`）；
`r137_counterexample_repeat_arc_even_sep`（前提 `¬ undMult ≤ 2`）。

**义务（`def … : Prop`，不计为定理，单列）**：
`r137_rank_one_envelope_unconditional_open`、`r137_unicyclic_revisit_le_one_open`（2 个，均未断言）。

## 6. 非空性（non-vacuity）证人

- `r137_rank_zero_witness`：`rUsedUpTo blank 3 = 0 ∧ undMult blank 3 (0,0) (1,0) = 1`（秩 0 界 `≤ 1` 被**恰好**取到）。
- `r137_rank_one_witness`：`rUsedUpTo twoBlack 12 = 1 ∧ undMult twoBlack 12 (2,0) (3,0) = 2`（秩 1 界 `≤ 2` 被**恰好**取到）。
- `r137_blank_even_sep_witness`：`blank` 的重复弧 `(0,0) → (-1,0)` 在步 `4`、`8` 两次穿越，
  `(run blank 4).pos = (run blank 8).pos` 且 `(8 - 4) % 2 = 0`（偶间隔不变量被**恰好**取到）。

三条证人都是纯 kernel `decide`，`#print axioms` 输出为 `[]`（无公理）。

## 7. 公理表（printed / total）

`#print axioms` **printed/total = 15/15**（每个定理一条，无遗漏）。

| 定理 | axioms |
|---|---|
| `r137_dir_horizontal_toggle` | `[propext]` |
| `r137_dir_horizontal_of_sub` | `[propext, Quot.sound]` |
| `r137_same_pos_even_sep` | `[propext, Quot.sound]` |
| `r137_same_arc_even_sep` | `[propext, Quot.sound]` |
| `r137_same_edge_implies_same_arc` | `[propext, Quot.sound]` |
| `r137_edge_revisit_even_sep` | `[propext, Quot.sound]` |
| `r137_rank_one_EupTo_eq_VupTo` | `[propext, Quot.sound]` |
| `r137_rank_one_revisit_eq_excess` | `[propext, Quot.sound]` |
| `r137_rank_one_counterexample_obstruction_sharpened` | `[propext, Classical.choice, Quot.sound]` |
| `r137_exists_two_of_two_le_length` | `[propext]` |
| `r137_counterexample_repeat_arc_even_sep` | `[propext, Classical.choice, Quot.sound]` |
| `r137_rank_zero_witness` | `[]` |
| `r137_rank_one_witness` | `[]` |
| `r137_blank_even_sep_witness` | `[]` |
| `r137_rank_one_word_master` | `[propext, Classical.choice, Quot.sound]` |

**公理集 ⊆ `{propext, Classical.choice, Quot.sound}`**。无 `sorry`、无 `axiom`、无
`native_decide`、无 `Lean.ofReduceBool`、无 `sorryAx`（`Classical.choice` 仅经上游
`Round62.exists_consecutive_triple_of_count_ge_three` / `List.pairwise_lt_range` 进入，
与 Round 62 基线一致；`decide` 证人零公理）。

## 8. 结论

在 Front C 的秩-1 走廊上，本 lane 以纯字层级论证把"周期 2 来回"形式化为三个可复用不变量
（轴逐步翻转、同格偶间隔、无向重访 = 同向 + 偶间隔），并把 Round 136 的核障碍锐化为带
`3 ≤ undMult` 与"有向弧偶间隔两次穿越"两条额外必要条件的核定理。无条件包络与
`r136_unicyclic_revisit_le_one_open` 仍为诚实 OPEN；本 lane 的贡献是**把未来搜索目标从
"任意单环窗口"窄化为"必须携带偶间隔重复弧的单环窗口"**，并给出全部非空性证人。
