# ROUND26 P5 — `n = 10` (`M = 5`) cut-location classification (Front A)

## 1. 交付物

- **Lean 模块**：`scratch-codex/persist-a-width/A293WidthTenCutClassification.lean`
- **行数**：330 行
- **md5（前后一致）**：`ede5543da9e22899811157a23241bc5d`
  - 编译前 `ede5543da9e22899811157a23241bc5d`
  - 编译后 `ede5543da9e22899811157a23241bc5d`（源文件在编译期间未改变）
- **编译命令**（未跑 `lake build`，未触碰 `SingleBlackEarly` / `SingleBlackFull`）：

```
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
cd /root/langtonsant/scratch-codex/persist-a-width
/usr/local/bin/lean -M1536 -DwarningAsError=true -o A293WidthTenCutClassification.olean A293WidthTenCutClassification.lean
```

- **EXIT**：`0`
- **wall**：`≈ 1.65 s`（`-M1536 -DwarningAsError=true`，复跑稳定；首次成功编译约 1.36 s）
- 无 warning（`-DwarningAsError=true` 下任何 warning 都会失败），无 error。

## 2. 块族来源与规模

`n = 10` 对应的块族表直接复用 **`A232.allEightCutFree10`**（8 块），未另造第二套块表。

- 来源：round 232 `A232AllEightCutFreeWitnesses.lean`，即 `a224_n10_survivors.jsonl` 中 `"cuts": []` 的 8 条记录，按文件顺序 `cf10_1 … cf10_8`。
- 规模：`|allEightCutFree10| = 8`，`Nodup`（A232 已证）。
- 这是 `A234.allEightN8`（n = 8 的 8 块幸存者表）在 n = 10 处的**精确对应**：`A239.n8_vs_n10_separation_master` 已把二者并列为 `N8Regime` / `N10Regime`。

（说明：A291 未定义 n = 10 的块族**表**；其 n = 10 内容是参数化形状 `n10ShapeWitness j = C6 ++ OddZeroRep j`。本文件按"复用既有块族表"原则取 `allEightCutFree10`，并把 `n10ShapeWitness 1` 仅用作 k = 3 的"另一侧"证人，不另建表。）

## 3. 判决结果（每行 k 的成立块清单）

对每个 `B ∈ allEightCutFree10` 与每个半边宽切位 `k ∈ {1,2,3,4}`，判决 `A243.CutAtM 5 k B`。

| k | 分解 | 在 `allEightCutFree10` 中成立的块（具体名单） | 结果 |
|---|---|---|---|
| 1 | 2 + 8 | ∅（无） | 全灭 |
| 2 | 4 + 6 | ∅（无） | 全灭 |
| 3 | 6 + 4 | ∅（无） | 全灭 |
| 4 | 8 + 2 | ∅（无） | 全灭 |

即 **8 块 `cf10_1 … cf10_8` 对全部四个非平凡切位 k 均无匹配切**：`n10CutVerdict B = ¬CutAtM 5 1 B ∧ ¬CutAtM 5 2 B ∧ ¬CutAtM 5 3 B ∧ ¬CutAtM 5 4 B`。

这与 n = 8 形成鲜明对比：n = 8 仅 `k = 2` 一行全灭（切位障碍**局域化**在中点），n = 10 则**四个切位全部全灭**（切位障碍**均匀分布**）。

## 4. `decide` 规模与耗时

- **核心证书**：单条 `List.all` 证书
  `allEightCutFree10_cut_verdict_certificate : allEightCutFree10.all n10CutVerdictDec = true`，
  一次 kernel `decide` 覆盖 8 块 × 4 切位 = **32 次 `CutAtM`** = **64 次 `MatchAt`**（每次在宽度 ≤ 5 的闭合列表上做计数算术）。
- **证人证书**：4 条独立 kernel `decide` 证人（`n10_cut_one/two/three/four_witness_M`），每条一次 `CutAtM`。
- **耗时**：`-M1536` 下全部（含 `#print axioms`）约 **1.65 s**；远低于 1536 MB 上限，无降级必要。
- **提升路径**（真证，非 `native_decide`）：
  1. `all_true_of_list_all`（对 `List` 归纳证明的组合引理，与 A292 同证）把 `List.all` 证书提升为逐点 `∀ B ∈ allEightCutFree10, n10CutVerdict B`。
  2. 独立交叉验证：`cutAtM_false_of_cutFree`（真证）+ A232 的 `allEightCutFree10_all_cut_free` 给出第二条证明 `allEightCutFree10_cut_verdict_from_cutFree`，与 `decide` 证书互不依赖。

## 5. 公理集 / printed / total

- **公理集** ⊆ `{propext, Classical.choice, Quot.sound}`；实测只出现 **`{propext, Quot.sound}`**，**无 `Classical.choice`**，无 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`。
- **printed/total**：`23 / 23`（全部 `theorem` 均 `#print axioms`；`abbrev`/`def` 计账定义不计入内容）。
- 明细：
  - `[]`（axiom-free，**10** 条）：`allEightCutFree10_cut_verdict_certificate`、`n10_cut_one/two/three/four_witness_M`、`exists_cut_one/two/three/four_witness`、`cutAtM_false_of_cutFree`。
  - `[propext]`（12 条）：`all_true_of_list_all`、`allEightCutFree10_cut_verdict`、`n10_no_cut_one/two/three/four`、`allEightCutFree10_nonempty`、`n10_no_cut_*_nonvacuous`（4 条）、`a293_n10_cut_classification_master`。
  - `[propext, Quot.sound]`（1 条）：`allEightCutFree10_cut_verdict_from_cutFree`。

## 6. 非空虚证人（每个否定结论的"另一侧"存在块）

每个"无块满足"的 k 行都配一个**族外**、满足 `CutAtM 5 k` 的显式半边宽 5 块，故否定非空（不是 `none known`，四项均有证人）：

| k | 证人 | 构造 | 匹配切 |
|---|---|---|---|
| 1 | `n10CutOneWitness` | `A219.B2 ++ A234.n8_1`（1 + 4） | `CutAtM 5 1` ✓ |
| 2 | `n10CutTwoWitness` | `A229.OddZeroWhole ++ A219.C6`（2 + 3） | `CutAtM 5 2` ✓ |
| 3 | `n10CutThreeWitness` | `A287.n10ShapeWitness 1 = C6 ++ OddZeroRep 1`（3 + 2） | `CutAtM 5 3` ✓ |
| 4 | `n10CutFourWitness` | `A234.n8_1 ++ A219.B2`（4 + 1） | `CutAtM 5 4` ✓ |

另有 `allEightCutFree10_nonempty`（`cf10_1 ∈ allEightCutFree10`）保证每个 k 行的否定结论在族上是非空的。

## 7. 结论的数学含义

- **n = 10 的障碍不是单一切位，而是"不可切分解"**。`allEightCutFree10` 的全部 8 个 `M = 5` 幸存者对 `k = 1,2,3,4` 均无匹配的半边宽切位：没有任何一个可写成两个匹配闭子块 `R ++ S`（宽度 `2k + 2(5-k) = 10`）。因此 n = 10 幸存者在闭块拼接下是**素元/不可分解**的。
- 结合 A224 的奇半边宽奇偶障碍（`M = 5` 为奇 ⇒ 无 `SpinCompatible`，即单奇偶态），n = 10 的 8 个幸存者同时是**单态**且**切自由**（cut-free）。
- 与 n = 8 对照：n = 8（`M = 4` 偶）的 8 个幸存者全部双态，且各自在 `k = 1` 或 `k = 3` 处可切，仅中点 `k = 2` 全灭；n = 10（`M = 5` 奇）的 8 个幸存者全部单态，且在**全部**非平凡切位不可切。这就是 A239 所述 `N8Regime`（可切）与 `N10Regime`（切自由）的切位判决层细化。

## 8. schema 通胀自检

- 未新建第二套块表（复用 `A232.allEightCutFree10`）。
- 未引入任何新公理、未 `sorry`/`axiom`/`opaque`/`native_decide`/`unsafe`/`implemented_by`/`Lean.ofReduceBool`。
- 未削弱假设、未把未证结论伪装成定理；`n10CutVerdict` 是 `abbrev : Prop` 计账谓词，已由证书逐点清空。
- open 清单：**空**（本文件无 `def … : Prop` 形式、未证成的开放猜想；`n10CutVerdict` 为已清空的计账谓词，非开放目标）。

## 9. 文件内部清单（23 条 theorem，全部打印）

`all_true_of_list_all`、`allEightCutFree10_cut_verdict_certificate`、`allEightCutFree10_cut_verdict`、`n10_no_cut_one/two/three/four`、`n10_cut_one/two/three/four_witness_M`、`exists_cut_one/two/three/four_witness`、`allEightCutFree10_nonempty`、`n10_no_cut_one/two/three/four_nonvacuous`、`cutAtM_false_of_cutFree`、`allEightCutFree10_cut_verdict_from_cutFree`、`a293_n10_cut_classification_master`。

GATE: EXIT=0 prints=23/23 axiomfree=10 open=0
