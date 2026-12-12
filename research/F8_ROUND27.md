# ROUND 27 — lane F8：第 17 族（q = 7）班级非空性审计（外部证据）

> **一句话结论.** `CaseI90`/`CaseI91` 的 **72 个 `case*_*` 类引理，一个都不是空类**：
> 72/72 在 t = 4…14 的 BFS 可达集中真的被命中，0 个「声明了但不可达」的类，
> 0 个「类非空但 `hleg` 永不满足」的类。**CaseI91 一旦修好编译，它的 60 条闭包是有内容的。**
>
> 同时纠正 round-26 的一处**转写错误**：其 §4.2 报告的「每个 t 多声明 1 个状态
> `(9t−2, South)`」是**转写假象**，不是 Lean 表的问题；按源码逐字解析，
> `pred90` 在 cap 窗口内**恰好等于**可达集（11/11 个 t 逐状态相等）。

**本 lane 只写两个文件**：`scripts/fam17_classes_round27.py` 与本报告。
未修改任何 `.lean`、未编辑 `research/CAMPAIGN_STATE.md`、未运行 `git add/commit`、
**未运行 `lake build`**、未编译任何 `Lean` 文件、未触碰 `SingleBlackEarly`/`SingleBlackFull`。
`CaseI91SeventeenthFamilyClasses.lean` 目前**不编译**（kernel 内存上限），本 lane 全程把它
当作**只读文本**解析，从不 `import`。

---

## 0. TIER 声明（先说信任边界）

> **TIER: EVIDENCE（kernel 之外的外部计算）**
>
> 本文所有数字都是**在 Lean 内核之外、穷举计算**得到的。它们**不是定理**，不是
> `native_decide`，不给 Lean 信任基增加任何东西；`t ≤ 14` 的普查对 `t > 14` 什么也没说。
> 本 lane **没有**、也无法在外部证明 `caseI86_step_open` / `no_drift_of_depth_cap86` /
> `caseI86_q7_full_linear_excess_open`。它证明的事只有一件：
> **这些条件句的前件在 t = 4…14 上可被实例化**（这是 `B147` / `BP142` 栽掉的那一项检查）。

---

## 1. 交付物 (a)：`CaseI91` 的 71 定理逐条分类

解析方式：对 `CaseI91SeventeenthFamilyClasses.lean` 做 `^(theorem|lemma) <name>` 正则扫描，
把签名（到 `:=` 为止）按**顶层括号**切成假设，再把每个假设化成**整数线性型**
（生成元 `1, t, L, m86 t`）——不是字符串匹配，所以 `t ≤ L − 1*(8t−1)` 与
`9*t − 2 ≤ L` 会被识别为同一个原子。分类结果：

| 类别 | 条数 |
|:--|--:|
| `case91_*` 步骤闭包（结论 = `pred90` 后半 ∧ `phi86` 前进，both halves） | **60** |
| 类闭包 / 家族求值（`X90_r2`, `X90_r3`, `c90_r2`, `c90_r3`） | **4** |
| 算术助手（`X86_lowK`, `c86_lowK`, `X86_eq_t1`, `c86_eq_t1`, `X86_r1_wide`, `c86_r1_wide`, `m86_even_mod`） | **7** |
| 见证 / 非空性（witness / non-vacuity） | **0** |
| 其它 | **0** |
| **合计** | **71** |

*TIER: EVIDENCE.*

**读法（两个要紧的事实）：**

1. **`CaseI91` 里没有任何一条 witness/非空性定理。** 整个模块把「这 72 个类真的会发生」
   完全交给外部（也就是本 lane 这种普查）。这是 `B147`/`BP142` 同类风险的结构性来源：
   一个只由条件句组成的模块，读起来 71/71 都是定理，但它对 Langton's ant 说了多少，
   完全取决于前件是否可满足——而模块本身没有任何一条把这件事钉住。
2. **60 + 12 = 72**：`CaseI91` 的 60 条加上 `CaseI90` 已证的 12 条，正好铺满 `pred90`
   的 72 个类。也就是说：**这条 lane 的普查是该批闭包唯一的非空性证据**，因此
   §3 的逐条表格是本轮最高价值的输出。

（另：60 条 `case91_*` 里有 **38 条**在某个颜色分支上用 `exfalso` 收尾——该颜色在
该类里 `hleg` 不可满足。§3.3 会指出这与普查完全一致：这 38 个类的每个可达成员
**恰好只有 1 个合法后继**。）

---

## 2. 交付物 (b)：第 17 族可达性普查（独立重算，不抄表）

引擎与 round-25/26 **第三条代码路径**：

| 环节 | round 25 | round 26 | **本 lane (round 27)** |
|:--|:--|:--|:--|
| 状态表示 | 元组 `(L,d)` in `set` | 打包整数 `4L+d` | 元组 `(L,d)` in `set` |
| 闭包搜索 | `deque` BFS | 显式栈 DFS | `deque` BFS，**每个后继都记边** |
| 势判定 | 层 BFS 标号 + `parent` | 带权并查集 | 层 BFS 标号（同时记 BFS 父指针） |
| cap 搜索 | 从 `a+2b−1` 线性上扫 | 倍增 + 二分 | 从 `a+2b−1` **线性上扫** |
| 类表来源 | 不涉及 | **手写转写** 72 条 clause | **直接从 `.lean` 文本解析** |

`pred90` 的 72 条 clause 是**从源码文本解析**出来的：按 `∨` 切、再按 `∧` 切、
再用一个递归下降表达式解析器把每个原子化成线性型。**因此本 lane 的类表不可能
"抄错"，它与源码逐 token 同源**（自测 T8 断言 17+19+17+19 = 72 与抬头一致）。

### 2.1 逐 t 主表

| t | a=9t-1 | b=8t-1 | m86 | cap86 (claim) | **measured cap** | match | states | levels | pred90-cover | pred90-declared | over-declared | classes hit | closure | phi86 | walk |
|--:|--:|--:|--:|--:|--:|:--|--:|--:|--:|--:|--:|--:|:--|:--|:--|
| 4 | 35 | 31 | 0 | 97 | **97** | YES | 96 | 73 | 96 | 96 | 0 | 70 | OK | 0 mism | True (-31, 35) |
| 5 | 44 | 39 | 2 | 124 | **124** | YES | 166 | 125 | 166 | 166 | 0 | 72 | OK | 0 mism | True (39, -44) |
| 6 | 53 | 47 | 2 | 149 | **149** | YES | 166 | 125 | 166 | 166 | 0 | 72 | OK | 0 mism | True (-47, 53) |
| 7 | 62 | 55 | 4 | 176 | **176** | YES | 236 | 177 | 236 | 236 | 0 | 72 | OK | 0 mism | True (55, -62) |
| 8 | 71 | 63 | 4 | 201 | **201** | YES | 236 | 177 | 236 | 236 | 0 | 72 | OK | 0 mism | True (-63, 71) |
| 9 | 80 | 71 | 6 | 228 | **228** | YES | 306 | 229 | 306 | 306 | 0 | 72 | OK | 0 mism | True (71, -80) |
| 10 | 89 | 79 | 6 | 253 | **253** | YES | 306 | 229 | 306 | 306 | 0 | 72 | OK | 0 mism | True (-79, 89) |
| 11 | 98 | 87 | 8 | 280 | **280** | YES | 376 | 281 | 376 | 376 | 0 | 72 | OK | 0 mism | True (87, -98) |
| 12 | 107 | 95 | 8 | 305 | **305** | YES | 376 | 281 | 376 | 376 | 0 | 72 | OK | 0 mism | True (-95, 107) |
| 13 | 116 | 103 | 10 | 332 | **332** | YES | 446 | 333 | 446 | 446 | 0 | 72 | OK | 0 mism | True (103, -116) |
| 14 | 125 | 111 | 10 | 357 | **357** | YES | 446 | 333 | 446 | 446 | 0 | 72 | OK | 0 mism | True (-111, 125) |

列义：`cap86 (claim) = 25t−3+m86 t`（**只用于最后比对，从不作为输入**）；
`measured cap` = 本引擎线性上扫测出的 cap；`pred90-cover` = 可达状态中满足 `pred90` 的个数
（要等于 `states`）；`pred90-declared` = cap 窗口内 `pred90` 声明的状态数；
`over-declared` = 声明了但 BFS 不可达；`closure` = 每个可达状态的两条合法后继仍落在
`pred90` 内；`phi86` = `phi86` 字面转写与 BFS 逼出的层势逐层比对（0 失配 = 完全一致）；
`walk` = `H = cap+1` 处「闭合无向游走、总位移非零」障碍证书的复验结果与总位移。

*TIER: EVIDENCE.*

**结论：**

* `cap86 t = 25t − 3 + m86 t` 在 **11/11 个 t** 上被独立复现，偏差 0；
  `ok(cap) = True` 且 `ok(cap+1) = False` 对每个 t 都成立，11/11 张 cap+1 障碍证书复验通过；
  `phi86` 在 2 363 个可达层上**逐层等于** BFS 逼出的势。
* **`pred90` 在 cap 窗口内与可达集逐状态相等**（`cover = declared = states`，`over = 0`，11/11 t）。
  这是比 round 26 更强的结论：不存在「多声明」的状态。

### 2.2 逐类普查（72 类 × 11 个 t 的可达成员数）

*TIER: EVIDENCE.*

| class | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | verdict |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:| :--|
| `E/b1/r1#0` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r2#1` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r3#2` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r4#3` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r5#4` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r6#5` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b1/r7#6` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b2/A#7` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b2/r1#8` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `E/b2/r2#9` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b2/r3#10` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b2/r4#11` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b2/r5#12` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b2/r6#13` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b2/r7#14` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b3/A_m2#15` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `E/b3/B#16` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b1/A#0` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b1/eq#1` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | reachable every t |
| `N/b1/r1#2` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b1/r2#3` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b1/r3#4` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b1/r4#5` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b1/r5#6` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b1/r6#7` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b1/r7#8` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `N/b2/A#9` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r1#10` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r2#11` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r3#12` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r4#13` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r5#14` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r6#15` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b2/r7#16` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b3/A#17` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `N/b3/B#18` | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | reachable 10/11 t (empty at t=4) |
| `W/b0/A#0` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b0/r1#1` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r2#2` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r3#3` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r4#4` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r5#5` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r6#6` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b0/r7#7` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `W/b1/A#8` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r1#9` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r2#10` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r3#11` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r4#12` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r5#13` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r6#14` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b1/r7#15` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `W/b2/A_m-1#16` | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | reachable 10/11 t (empty at t=4) |
| `S/b0/A#0` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r1#1` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r2#2` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r3#3` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r4#4` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r5#5` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r6#6` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b0/r7#7` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b1/A#8` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b1/r1#9` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b1/r2#10` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b1/r3#11` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b1/r4#12` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b1/r5#13` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b1/r6#14` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b1/r7#15` | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | reachable every t |
| `S/b2/A#16` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |
| `S/b2/eq#17` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | reachable every t |
| `S/b2/r1#18` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | reachable every t |

**读数（三种情况，只有第一种是真问题）：**

| 情况 | 类数 | 说明 |
|:--|--:|:--|
| 每个 t 都可达 | **70** | 非空 |
| 只在部分 t 可达（`N/b3/B`、`W/b2/A`） | **2** | **仅在 t = 4 为空，且是「类谓词本身在窗口内无解」**，t ≥ 5 全部可达 |
| **从不可达（声明了但没有可达成员）** | **0** | **没有任何"空真"类** |

**「over-declared 状态」与「unreachable 类」的清单：**

| 项目 | round-26 (公开表) | **本 lane（源码解析）** |
|:--|:--|:--|
| 声明了但 BFS 不可达的**状态**（每个 t） | 1 个：`(9t−2, South)` | **0 个** |
| 声明了但永不可达的**类** | 0 | **0** |
| 只在个别 t 为空的类 | 2（t = 4 的 `N/b3/B`、`W/b2/A`） | 同样 2 个（一致） |

### 2.3 一处**对 round-26 的更正**（外部证据，源码为准）

round 26 §4.2 报告「`pred90` 在每个 t 比 BFS 多声明恰好 1 个状态 `(9t−2, South)`（类
`S/b1/r1`）」，并把它解释成「表比 cap 窗口略宽」的良性超声明。**这是其手写转写的假象。**
`CaseI90SeventeenthFamilyExtend.lean` 里 **band 1** 的 run-1 下界写的是 `t ≤ o`，
即 `t ≤ L - 1 * (8 * t - 1)`；只有 band 0 才用 `1*t − 1`。round-26 的 `_lo_run_ws`
把 west band 0/1 与 south band 0/1 **统一**成了 `1*t − 1 ≤ o`，于是多给了 `o = t−1`
的那一个状态：

| 源行（run 1 的 clause） | 源码实际写的 | round-26 转写用的 |
|:--|:--|:--|
| `CaseI90...lean:179`（west **b0** r1） | `1 * t - 1 ≤ L` | `1*t − 1 ≤ o` ✅ |
| `CaseI90...lean:187`（west **b1** r1） | **`t ≤ L - 1*(8*t-1)`** | `1*t − 1 ≤ o` ❌ 下界松 1（被 parity 掩盖，不显现） |
| `CaseI90...lean:197`（south **b0** r1） | `1 * t - 1 ≤ L` | `1*t − 1 ≤ o` ✅ |
| `CaseI90...lean:205`（south **b1** r1） | **`t ≤ L - 1*(8*t-1)`** | `1*t − 1 ≤ o` ❌ 下界松 1（可显现） |

影响：west band 1 那条因为 `o = t−1` 时 parity 合取 `(o+t) % 2 = 0` 恰好不成立而被掩盖；
south band 1 那条的 parity 是 `= 1`，恰好在 `o = t−1` 成立，于是**每个 t 多出
`(9t−2, South)` 一个状态**——正是 round 26 报的那一个。

`--diff-round26` 会现场跑这个比对（**只读** `import` round-26 脚本，不改它）：

```bash
python3 scripts/fam17_classes_round27.py --diff-round26
```

```
   t   states   differing  detail
   4       96           1  [(34, 'S') r26-only]
   5      166           1  [(43, 'S') r26-only]
   ...
  14      446           1  [(124, 'S') r26-only]
   total differing states on t = 4..14: 11
```

即 **11 个 t、每个 t 恰好 1 个状态、方向恒为 South、位置恒为 `9t−2`**，与 round-26 的
报告值逐位相同——但差异的**方向**说明了问题：是 round-26 的转写**多**说了一个状态，
不是 Lean 的表多说。

**对后续 lane 的直接影响：**

* 60 个未闭类的普查口径不变（类集合逐类相同，只有 south band 1 r1 的下界更紧）；
* 「`pred90` 恰好等于可达集」比「多 1 个状态」更有利于装配 master 定理：
  不需要为超声明状态另写边界引理；
* **不要**把 round-26 的 `S/b1/r1` 超声明当成已知事实引用。类级结论（72 类非空、完备、
  封闭）不受影响，且现在更强。

---

## 3. 交付物 (c)：`case91_*` / `case90_*` 逐条非空性（本轮最高价值输出）

对每条定理：把它的假设集（`hk`, `h1`, `h2`, `h3`，**不含** `hleg` 与 `4 ≤ t`）化成
原子集，在源码解析出的 72 条 clause 里做**精确匹配**（72/72 命中，0 歧义，0 落空，
且 §自测 T10 断言了这一点）。然后在该类上跑普查：

* `pop` = 该类在 t = 4…14、`H = cap86 t` 下的**可达成员数**（不是「窗口内成员数」）；
* `inst` = 这些成员中**同时满足 `hleg`** 的 `(状态, 颜色)` 对数，
  即**该定理前件被真实实例化的次数**——这是「非空性」的硬口径；
* `sem` = 在这些实实例上，结论（`pred90` 后继成员 ∧ `phi86` 前进）被违反的次数。

> **判据：`inst = 0` ⇒ 该定理是空真（前件永假）；`inst > 0` ⇒ 非空。**
> `B147` 与 `BP142` 正是栽在 `inst = 0` 上。

### 3.1 `case91_*`（60 条，`CaseI91` 声明）

*TIER: EVIDENCE.*

| # | theorem | matched `pred90` class | reachable members `pop` | instantiations `inst` | sem fails | verdict |
|--:|:--|:--|--:|--:|--:|:--|
| 1 | `case91_E_b1_r1` | `E/b1/r1#0` | 41 | 82 | 0 | reachable |
| 2 | `case91_E_b1_r2` | `E/b1/r2#1` | 41 | 82 | 0 | reachable |
| 3 | `case91_E_b1_r3` | `E/b1/r3#2` | 41 | 82 | 0 | reachable |
| 4 | `case91_E_b2_A` | `E/b2/A#7` | 41 | 82 | 0 | reachable |
| 5 | `case91_E_b2_r1` | `E/b2/r1#8` | 41 | 71 | 0 | reachable |
| 6 | `case91_E_b2_r2` | `E/b2/r2#9` | 52 | 52 | 0 | reachable |
| 7 | `case91_E_b2_r3` | `E/b2/r3#10` | 52 | 52 | 0 | reachable |
| 8 | `case91_E_b2_r4` | `E/b2/r4#11` | 52 | 52 | 0 | reachable |
| 9 | `case91_E_b2_r5` | `E/b2/r5#12` | 52 | 52 | 0 | reachable |
| 10 | `case91_E_b2_r6` | `E/b2/r6#13` | 52 | 52 | 0 | reachable |
| 11 | `case91_E_b2_r7` | `E/b2/r7#14` | 52 | 52 | 0 | reachable |
| 12 | `case91_E_b3_A_m2` | `E/b3/A_m2#15` | 52 | 52 | 0 | reachable |
| 13 | `case91_E_b3_B` | `E/b3/B#16` | 41 | 41 | 0 | reachable |
| 14 | `case91_N_b1_A` | `N/b1/A#0` | 41 | 41 | 0 | reachable |
| 15 | `case91_N_b1_eq` | `N/b1/eq#1` | 11 | 11 | 0 | reachable |
| 16 | `case91_N_b1_r1` | `N/b1/r1#2` | 41 | 82 | 0 | reachable |
| 17 | `case91_N_b1_r2` | `N/b1/r2#3` | 52 | 104 | 0 | reachable |
| 18 | `case91_N_b1_r3` | `N/b1/r3#4` | 52 | 104 | 0 | reachable |
| 19 | `case91_N_b1_r4` | `N/b1/r4#5` | 52 | 104 | 0 | reachable |
| 20 | `case91_N_b1_r7` | `N/b1/r7#8` | 52 | 104 | 0 | reachable |
| 21 | `case91_N_b2_A` | `N/b2/A#9` | 41 | 82 | 0 | reachable |
| 22 | `case91_N_b2_r1` | `N/b2/r1#10` | 41 | 41 | 0 | reachable |
| 23 | `case91_N_b2_r2` | `N/b2/r2#11` | 41 | 41 | 0 | reachable |
| 24 | `case91_N_b2_r3` | `N/b2/r3#12` | 41 | 41 | 0 | reachable |
| 25 | `case91_N_b2_r4` | `N/b2/r4#13` | 41 | 41 | 0 | reachable |
| 26 | `case91_N_b2_r5` | `N/b2/r5#14` | 41 | 41 | 0 | reachable |
| 27 | `case91_N_b2_r6` | `N/b2/r6#15` | 41 | 41 | 0 | reachable |
| 28 | `case91_N_b2_r7` | `N/b2/r7#16` | 41 | 41 | 0 | reachable |
| 29 | `case91_N_b3_A` | `N/b3/A#17` | 41 | 41 | 0 | reachable |
| 30 | `case91_N_b3_B` | `N/b3/B#18` | 30 | 30 | 0 | reachable |
| 31 | `case91_S_b0_A` | `S/b0/A#0` | 41 | 41 | 0 | reachable |
| 32 | `case91_S_b0_r1` | `S/b0/r1#1` | 41 | 41 | 0 | reachable |
| 33 | `case91_S_b0_r2` | `S/b0/r2#2` | 41 | 41 | 0 | reachable |
| 34 | `case91_S_b0_r3` | `S/b0/r3#3` | 41 | 41 | 0 | reachable |
| 35 | `case91_S_b0_r4` | `S/b0/r4#4` | 41 | 41 | 0 | reachable |
| 36 | `case91_S_b0_r5` | `S/b0/r5#5` | 41 | 41 | 0 | reachable |
| 37 | `case91_S_b0_r6` | `S/b0/r6#6` | 41 | 41 | 0 | reachable |
| 38 | `case91_S_b0_r7` | `S/b0/r7#7` | 41 | 41 | 0 | reachable |
| 39 | `case91_S_b1_A` | `S/b1/A#8` | 41 | 41 | 0 | reachable |
| 40 | `case91_S_b1_r1` | `S/b1/r1#9` | 41 | 82 | 0 | reachable |
| 41 | `case91_S_b1_r2` | `S/b1/r2#10` | 52 | 104 | 0 | reachable |
| 42 | `case91_S_b1_r3` | `S/b1/r3#11` | 52 | 104 | 0 | reachable |
| 43 | `case91_S_b1_r4` | `S/b1/r4#12` | 52 | 104 | 0 | reachable |
| 44 | `case91_S_b1_r7` | `S/b1/r7#15` | 52 | 104 | 0 | reachable |
| 45 | `case91_S_b2_A` | `S/b2/A#16` | 41 | 82 | 0 | reachable |
| 46 | `case91_S_b2_eq` | `S/b2/eq#17` | 11 | 11 | 0 | reachable |
| 47 | `case91_S_b2_r1` | `S/b2/r1#18` | 41 | 41 | 0 | reachable |
| 48 | `case91_W_b0_A` | `W/b0/A#0` | 41 | 41 | 0 | reachable |
| 49 | `case91_W_b0_r1` | `W/b0/r1#1` | 52 | 52 | 0 | reachable |
| 50 | `case91_W_b0_r2` | `W/b0/r2#2` | 52 | 52 | 0 | reachable |
| 51 | `case91_W_b0_r3` | `W/b0/r3#3` | 52 | 52 | 0 | reachable |
| 52 | `case91_W_b0_r4` | `W/b0/r4#4` | 52 | 52 | 0 | reachable |
| 53 | `case91_W_b0_r5` | `W/b0/r5#5` | 52 | 52 | 0 | reachable |
| 54 | `case91_W_b0_r6` | `W/b0/r6#6` | 52 | 52 | 0 | reachable |
| 55 | `case91_W_b0_r7` | `W/b0/r7#7` | 52 | 52 | 0 | reachable |
| 56 | `case91_W_b1_A` | `W/b1/A#8` | 41 | 82 | 0 | reachable |
| 57 | `case91_W_b1_r1` | `W/b1/r1#9` | 41 | 82 | 0 | reachable |
| 58 | `case91_W_b1_r2` | `W/b1/r2#10` | 41 | 82 | 0 | reachable |
| 59 | `case91_W_b1_r3` | `W/b1/r3#11` | 41 | 82 | 0 | reachable |
| 60 | `case91_W_b2_A` | `W/b2/A_m-1#16` | 30 | 60 | 0 | reachable |

### 3.2 `case90_*`（12 条，`CaseI90` 已 kernel 证明）

*TIER: EVIDENCE.*

| # | theorem | matched class | pop | inst | sem | verdict |
|--:|:--|:--|--:|--:|--:|:--|
| 1 | `case90_E_b1_r4` | `E/b1/r4#3` | 41 | 82 | 0 | reachable |
| 2 | `case90_E_b1_r5` | `E/b1/r5#4` | 41 | 82 | 0 | reachable |
| 3 | `case90_E_b1_r6` | `E/b1/r6#5` | 41 | 82 | 0 | reachable |
| 4 | `case90_E_b1_r7` | `E/b1/r7#6` | 41 | 82 | 0 | reachable |
| 5 | `case90_N_b1_r5` | `N/b1/r5#6` | 52 | 104 | 0 | reachable |
| 6 | `case90_N_b1_r6` | `N/b1/r6#7` | 52 | 104 | 0 | reachable |
| 7 | `case90_S_b1_r5` | `S/b1/r5#13` | 52 | 104 | 0 | reachable |
| 8 | `case90_S_b1_r6` | `S/b1/r6#14` | 52 | 104 | 0 | reachable |
| 9 | `case90_W_b1_r4` | `W/b1/r4#12` | 41 | 82 | 0 | reachable |
| 10 | `case90_W_b1_r5` | `W/b1/r5#13` | 41 | 82 | 0 | reachable |
| 11 | `case90_W_b1_r6` | `W/b1/r6#14` | 41 | 82 | 0 | reachable |
| 12 | `case90_W_b1_r7` | `W/b1/r7#15` | 41 | 82 | 0 | reachable |

### 3.3 汇总与一处结构性对照

*TIER: EVIDENCE.*

| 指标 | 值 |
|:--|--:|
| `case91_*` 条数 | 60 |
| 类在普查中**可达** | **60 / 60** |
| 前件**可实例化**（`inst > 0`） | **60 / 60** |
| 前件**空真**（`inst = 0`） | **0** |
| 假设匹配不到任何 `pred90` clause | **0** |
| 结论在实实例上被违反（`sem > 0`） | **0**（共 3 588 次实例化） |
| `case90_*` 同类指标 | **12 / 12 可达、12/12 可实例化、0 空真** |

**`exfalso` 分支与普查的一致性（交叉验证，不是循环论证）：**

| 子集 | 条数 | 普查现象 |
|:--|--:|:--|
| 证明里用 `exfalso` 杀掉一个颜色分支 | 38 | 每个可达成员**恰好 1 个**合法后继（`inst = pop`），另一颜色 `hleg` 不可满足 —— 与 `exfalso` 完全对应 |
| 未用 `exfalso` | 21 | 每个可达成员**2 个**合法后继（`inst = 2·pop`） |
| 未用 `exfalso` 的例外 | 1（`case91_E_b2_r1`） | `pop=41, inst=71`：每个 t 恰有**一个**成员（该类最上层 `L`）走黑格会越过 `cap86 t`，只有白格合法 |

最后一行是唯一一处「证明形状」与「普查」不完全镜像的地方，原因是那一个成员落在
cap 边界上（例如 t = 4：`L = 67`，黑格后继 `L+b = 98 > cap = 97`），`hleg` 恰好排除它——
这正是 `hleg` 假设存在的意义，不是缺陷。

### 3.4 t = 4 的两个「算术空类」

`N/b3/B` 与 `W/b2/A` 在 **t = 4 时的类谓词本身无解**（与可达性无关）：

* `N/b3/B`：`t = 4, m86 = 0` ⇒ 下界与上界都逼出 `o = 4`，而 parity 合取
  `(o + t) % 2 = 1` 在 `o = 4, t = 4` 时为 `0 ≠ 1` ⇒ 该 t 下无解；
* `W/b2/A`：上界是 `o ≤ m86 t − 1 = −1`，但 band 2 的定义给出 `o ≥ 0` ⇒ 无解。

这两条对应的定理（`case91_N_b3_B`、`case91_W_b2_A`）在 t = 4 上空真，**在 t = 5…14 上
被真实实例化 30 次与 60 次**，因此整体非空。这是参数边界现象，应在 master 定理里
作为 `t = 4` 特例记账，而不是缺陷。

---

## 4. 交付物 (d)：家族 16 阳性对照（`cap84 t = 22t − 3 + m84 t`，64 类）

同一份引擎、只换常数（`(8t−1, 7t−1)`、`pred88`、`w = 7`）；`pred88` 同样**从源码解析**
（自测断言 64 条 = 15+17+15+17，与模块抬头 "64 atomic offset classes" 一致）。

*TIER: EVIDENCE.*

| t | a=8t−1 | b=7t−1 | m84 | cap84（已接受的律） | **measured** | match | states | levels | cover | declared | over | classes hit | closure |
|--:|--:|--:|--:|--:|--:|:--|--:|--:|--:|--:|--:|--:|:--|
| 4 | 31 | 27 | 0 | 85 | **85** | YES | 84 | 64 | 84 | 84 | 0 | 62 | OK |
| 5 | 39 | 34 | 2 | 109 | **109** | YES | 146 | 110 | 146 | 146 | 0 | 64 | OK |
| 6 | 47 | 41 | 2 | 131 | **131** | YES | 146 | 110 | 146 | 146 | 0 | 64 | OK |
| 7 | 55 | 48 | 4 | 155 | **155** | YES | 208 | 156 | 208 | 208 | 0 | 64 | OK |
| 8 | 63 | 55 | 4 | 177 | **177** | YES | 208 | 156 | 208 | 208 | 0 | 64 | OK |
| 9 | 71 | 62 | 6 | 201 | **201** | YES | 270 | 202 | 270 | 270 | 0 | 64 | OK |
| 10 | 79 | 69 | 6 | 223 | **223** | YES | 270 | 202 | 270 | 270 | 0 | 64 | OK |
| 11 | 87 | 76 | 8 | 247 | **247** | YES | 332 | 248 | 332 | 332 | 0 | 64 | OK |
| 12 | 95 | 83 | 8 | 269 | **269** | YES | 332 | 248 | 332 | 332 | 0 | 64 | OK |
| 13 | 103 | 90 | 10 | 293 | **293** | YES | 394 | 294 | 394 | 394 | 0 | 64 | OK |
| 14 | 111 | 97 | 10 | 315 | **315** | YES | 394 | 294 | 394 | 394 | 0 | 64 | OK |

**对照结论：`cap84` 11/11 复现，64/64 类都被 BFS 命中，`pred88` 100% 覆盖可达集且后继封闭，
`over-declared = 0`。** 与 round-26 的家族 16 表逐行相同（cap / states / levels 全部一致）。
`states/levels/edges` 与 round-26 的对照表逐行 0 差 ⇒ 引擎没有为第 17 族"调参"。

（家族 16 的 `N/b3/B`、`W/b2/A` 同样只在 t = 4 为空，与家族 17 的症状**同型** ——
说明这是窗口厚度的通用现象，不是第 17 族特有的问题。）

### 4.1 解析器的反向验证：用**能编译的**家族 16 模块校准

家族 16 的 64 条类引理在**已经编译通过**的 `CaseI88` / `CaseI89` 里（kernel 接受）。
把本 lane 的「定理假设集 ↔ 解析出的 `pred88` clause」匹配器套上去，就同时检验了解析器：

*TIER: EVIDENCE.*

| 模块 | `case*` 声明数 | 匹配到**唯一** clause | 未匹配（均无类假设，属计数/元数据引理） |
|:--|--:|--:|:--|
| `CaseI88Fam16Q6PerClassStepClosures.lean` | 60 | **59** | 1（`caseI88_closed_count_ok`） |
| `CaseI89Fam16RemainingClasses.lean` | 9 | **5** | 4（`caseI89_closed_total_ok`、`caseI89_added_here_ok`、`caseI89_open_classes_nil`、`caseI89_coverage`） |
| 合计 | 69 | **64** | 5 |

而且这 64 条与解析出的 64 条 `pred88` clause 构成**双射**（每个 clause 恰好被一条定理命中，
无遗漏、无重复）。也就是说：本 lane 的文本解析器在**一个 kernel 已接受的模块**上
精确重建了它的类结构 —— 同一套解析器用在 `CaseI91` 上，结果才可信。

---

## 5. 与 round-26 公开表的 diff（最后才读，只用于比对）

*TIER: EVIDENCE.*

| t | r26 cap | mine | Δ | r26 states | mine | Δ |
|--:|--:|--:|--:|--:|--:|--:|
| 4 | 97 | 97 | 0 | 96 | 96 | 0 |
| 5 | 124 | 124 | 0 | 166 | 166 | 0 |
| 6 | 149 | 149 | 0 | 166 | 166 | 0 |
| 7 | 176 | 176 | 0 | 236 | 236 | 0 |
| 8 | 201 | 201 | 0 | 236 | 236 | 0 |
| 9 | 228 | 228 | 0 | 306 | 306 | 0 |
| 10 | 253 | 253 | 0 | 306 | 306 | 0 |
| 11 | 280 | 280 | 0 | 376 | 376 | 0 |
| 12 | 305 | 305 | 0 | 376 | 376 | 0 |
| 13 | 332 | 332 | 0 | 446 | 446 | 0 |
| 14 | 357 | 357 | 0 | 446 | 446 | 0 |

差异行：**0**（cap / states / levels 三元组全部一致）。唯一实质差异是 §2.3 的
`over-declared` 从 1 变成 0（round-26 转写更宽），以及由此而来的「`pred90` 恰等于可达集」。

---

## 6. 自测（在打印任何表格之前跑；任一失败即抛异常）

*TIER: EVIDENCE.*

`68 / 68 PASS`，覆盖：

| 组 | 内容 |
|:--|:--|
| T1 | `turn`：黑左白右；`LEFT/RIGHT` 互逆 |
| T2 | `succPQ` 的 8 条 `hsuc := rfl` 事实（4 个方向 × 2 颜色 × 4 个 t），与 Lean 逐条比对 |
| T3 | `a86/b86/cap86`、`cap88` 与源码定义行**正则比对**；`m86` 偶数性与 `0 ≤ m86 ≤ t−3`；`cap t + 1 = …+2((t−1)/2)`；`k86` 三处切点 `8t−2 / 16t−3 / 24t−4` 与源码 if 链逐点一致 |
| T4 | `phi86 t (cap86 t) = (0,0)`（t = 4…40）且落在 band 3 |
| T5 | 线性型解析器（含分配律、`m86 t` 应用、括号剥离、parity 原子） |
| T6 | **双引擎闭包一致**：元组 BFS ≡ 打包整数 DFS（两族 × 3 个 t） |
| T7 | `ok(cap)` 真 / `ok(cap+1)` 假；cap+1 障碍证书可复验 |
| T8 | `pred90` 逐方向 clause 数 = 17/19/17/19 = 72；`pred88` = 64 |
| T9 | `CaseI91` 71 条定理、`CaseI90` 12 条 `case90_*`；每条 `case91_*` 都能解析出原子 |
| T10 | **72 条 `case*` 的假设集在 72 条 `pred90` clause 中恰好各命中 1 条（0 落空、0 歧义）**；同一匹配器在家族 16 上与 64 条 `pred88` clause 构成双射 |

---

## 7. 复现方式 / 运行时 / 文件

```bash
cd /root/langtonsant

# 全量报告（自测 + (a)(b)(c)(d) + diff + verdict）
python3 scripts/fam17_classes_round27.py

# 加上"源码解析 vs round-26 手写转写"的逐状态 diff（§2.3）
python3 scripts/fam17_classes_round27.py --diff-round26

# 较短区间 / 只要汇总
python3 scripts/fam17_classes_round27.py --tmax 12
python3 scripts/fam17_classes_round27.py --quiet

# 打印命令清单
python3 scripts/fam17_classes_round27.py --repro
```

* 运行时：**3–7 s**（纯 stdlib；无 RNG、无采样、无网络、**不写任何文件**）。
  连跑两次输出除 `runtime:` 行外**逐字节相同**（确定性）。
* 运行时**只读**三个 `.lean` 文件：`CaseI86SeventeenthFamilyPrefix.lean`（参数/势）、
  `CaseI90SeventeenthFamilyExtend.lean`（`pred90` + 12 条 `case90_*`）、
  `CaseI91SeventeenthFamilyClasses.lean`（71 定理）、
  `CaseI88Fam16Q6PerClassStepClosures.lean`（`pred88` 对照）。
  `--diff-round26` 额外**只读 import** `scripts/fam17_cap_bfs2.py`。

| 文件 | 状态 |
|:--|:--|
| `scripts/fam17_classes_round27.py` | **新建**（本 lane，1 614 行，md5 `4704afbd2068fd336e8662481b8cedfb`） |
| `research/F8_ROUND27.md` | **新建**（本报告） |
| `scripts/fam17_cap_bfs.py`（round 25） | 未改，md5 仍为 `81785a8a040c62a09f2d6da395b50d04` |
| `scripts/fam17_cap_bfs2.py`（round 26） | 未改，md5 仍为 `f160c77ee486e9aeacba78bb91c010aa` |
| 任何 `.lean` / `research/CAMPAIGN_STATE.md` | 未修改；未 `git add/commit`；未 `lake build` |

---

## 8. 本报告**没有**证明什么

* 全部是 kernel 之外的计算：不是定理，不进 Lean 信任基；`t > 14` 完全未涉及。
* 它**不**证明 `case91_*` / `case90_*` 的 Lean 证明本身正确（`CaseI91` 现在根本不编译，
  其日志是 `(kernel) excessive memory consumption detected`（资源/内存类错误，并**不是**
  类型不匹配）；修复是另一条 lane 的工作，本 lane 未做任何 Lean 侧判断）。
* 它**不**证明 `cap86` 是上确界（只证 t ≤ 14 处「势存在 / cap+1 处存在非零闭合游走」）。
* 它**不**证明 `pred90` 对 t > 14 恰好等于可达集；t ≤ 14 的 11 个点全等只是强证据。
* 它**不**给出 60 类的任何 Lean 证明，也不减少未闭类的数量。

---

## 9. Verdict 原文

```
== VERDICT ==
   cap86 reproduced (independent linear scan)               PASS
   family-16 control: cap84 + 64/64 classes                 PASS
   pred90 covers every reachable state                      PASS
   pred90 closed under successor                            PASS
   phi86 == BFS-forced potential                            PASS
   cap+1 closed-walk certificates                           PASS
   every case* hypothesis matches one pred90 clause          PASS
   statement semantics on live instantiations               PASS
   agreement with the round-26 published tables             PASS
   case*_* theorems with an unreachable/vacuous antecedent: 0

   F8-27: VERDICT=pass  t=4..14  pred90_classes=72  case91=60  case90=12
   TIER: EVIDENCE -- external exhaustive computation, not a theorem;
   nothing here enters the Lean trust base; t > 14 stays open.
```

**对本轮问题的直接回答：**

1. `CaseI91` 的 71 定理 = **60 条 `case91_*` 闭包 + 4 条 `X90_/c90_` 家族求值 + 7 条算术助手
   + 0 条见证**。
2. 72 个 `pred90` 类：**72 可达 / 0 不可达 / 0 超声明状态**；`pred90` 在 cap 窗口内
   **恰好等于**可达集（t = 4…14，11/11）。
3. **60 条 `case91_*` 的类全部可达、前件全部可实例化（0 空真）**，结论在 3 588 次实实例上
   **0 违反**；12 条已证的 `case90_*` 同样 12/12 非空。
4. 家族 16 对照 `cap84` 11/11、64/64 类命中，**未被本引擎改变**。
5. 附带更正：round-26 的「`S/b1/r1` 超声明 1 个状态」是**手写转写用错下界**
   （源码 band-1 run-1 是 `t ≤ o`，不是 `1·t−1 ≤ o`）；按源码解析，`over-declared = 0`。

```
VERDICT=pass
```
