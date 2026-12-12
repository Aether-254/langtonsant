# ROUND26 P4 — 端口电压单步下降下界 `c = 1`（Front B′）

## 1. 交付物

- **Lean 模块**：`scratch-codex/persist-bprime/B148PortVoltageLowerBound.lean`
- **行数**：403 行
- **md5（前后一致）**：`713c0a9a9a4371bc9f0846a872353617`
  - 编译前 `713c0a9a9a4371bc9f0846a872353617`
  - 编译后 `713c0a9a9a4371bc9f0846a872353617`（`lean -o` 只写 `.olean`，源文件在编译期间不变）
- **编译命令**（未跑 `lake build`，未触碰 `SingleBlackEarly` / `SingleBlackFull`）：

```
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
cd /root/langtonsant/scratch-codex/persist-bprime
/usr/local/bin/lean -M1536 -DwarningAsError=true -o B148PortVoltageLowerBound.olean B148PortVoltageLowerBound.lean
```

- **EXIT**：`0`
- **wall**：`≈ 6.8 s`（`-M1536 -DwarningAsError=true`，复跑稳定）
- 无 warning（`-DwarningAsError=true` 下任何 warning 都会失败），无 error。

## 2. 结论（直接回答任务）

**在 B145/B146 的端口电压框架下，wrapping run（严格下降 run）的端口电压单步下降有正下界 `c = 1`，且 `c = 1` 是紧的、与参数无关。**

- **`c = 0` 为假**：`turnVoltageUpTo_descent_not_zero` 证明任意一步严格下降的压降**恰好是 1 单位**，绝不可能是 0。因此"电压可任意小地单步下降"这一解读被排除。
- **无参数依赖**：`c = 1` 不依赖 `m`、不依赖层数、不依赖 `k`（winding number）；它是 `BP70.rightCount_succ` / `BP70.leftCount_succ` 的结构性事实（每个 phase 恰好给某一端口贡献 `+1`（白/右转）或 `−1`（黑/左转））。
- **累积**：`turnVoltageUpTo_descend_n` 证明严格下降 `n` 步给出 `V₀ − Vₙ = n`（`≥ c·n`，`c = 1` 取等号）。
- **"n 步内必触底"**：抽象层 `strict_run_hits_zero` 证明对任何 `c = 1` 且每步下降 ≥ 1 的非负势，从 `V` 出发严格下降 `V` 步必落 `0`（"`f 0` 步内触底"）；`cannot_descend_past_floor` 给出一般 `c` 的 `f 0 < c·n ⇒ 不可能 n 步严格下降`。

## 3. 层级分离（schema 通胀自检）

- **WORD 层（`Nat → Bool`）**：§1、§2 全部是真实 `Nat → Bool` 词 `w` 上的 `turnVoltageUpTo`（`BP144`，`rightCount − leftCount` 部分和）结论：单步三分法 `{+1,0,−1}`、两条 1-Lipschitz 界、下降恰 `1`、`c = 0` 否定、`V₀ − Vₙ = n` 累积、stdHighwaySE 的 `decide` 证人。全部结构性（`BP70` 后继递归 + `omega`），无 `decide` 墙。
- **ABSTRACT / PORT-SYSTEM 层（纯 `Nat` 算术，非词）**：§3、§4 是对任意非负整数势 `f : Nat → Nat` 的下降理论（`StepDescent`/`StrictRun` 为 `abbrev : Prop` 计账谓词，非开放目标）。它是端口系统量（如 `BP135.tailVoltageSlack` 取非负整数后）的适用形状，但**不冒充**任何词结论。
- **OPEN 层**：`b148_wrapping_run_word_open`（唯一 `def : Prop` 开放义务）——是否存在真实一致对角词，其某个**非负**端口电压势有长严格下降 run 至底。**未证成，保持 open**。`turnVoltageUpTo` 从 `0` 出发下降会变负，其自然底不是 `0`，故"触底"结论严格停留在抽象层；没有任何端口系统实例被重新包装成词证人。

## 4. 公理集 / printed / total

- **公理集** ⊆ `{propext, Classical.choice, Quot.sound}`；实测只出现 `[]`、`[propext]`、`[propext, Quot.sound]`、`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`、无 `native_decide`、无 `unsafe`、无 `implemented_by`。
- **printed/total**：`22 / 22`（全部 22 条 `theorem` 均 `#print axioms`；`abbrev`/`def` 计账定义不计入内容）。
- 明细：
  - `[]`（axiom-free，**1** 条）：`descent_numeral_witness`。
  - `[propext]`（1 条）：`ramp_zero`。
  - `[propext, Quot.sound]`（18 条）：word 层 10 条（`turnVoltageUpTo_succ_eq_of_right/left`、`_trichotomy`、`_le_add_one`、`_ge_sub_one`、`_descent_one`、`_descent_ge_one`、`_descent_not_zero`、`_descend_n`、`_descend_n_zero`）+ 抽象层 8 条（`descent_accumulate`、`descent_run_length`、`strict_run_hits_zero`、`cannot_descend_past_floor`、`ramp_at_V`、`ramp_strict`、`ramp_stepDescent`、`ramp_tightness`）。
  - `[propext, Classical.choice, Quot.sound]`（2 条）：`word_descent_witness`、`word_descent_witness_black`（`decide` 闭数值证人）。

## 5. 紧性 / 非空虚证人（每个结论的取等实例）

| 结论 | 证人 | 达到方式 |
|---|---|---|
| 单步下降 `c = 1`（word） | `word_descent_witness` + `word_descent_witness_black` | stdHighwaySE phase `1`：`inDir = east`、黑读、`E→N` 左转，东端口部分电压 `0 → −1`（降幅恰 1） |
| 累积 `V₀ − Vₙ = n`（word） | 同上（下降一步实例） | `turnVoltageUpTo_descend_n` 对任意严格下降 run 取等号 |
| 抽象 `c = 1` 紧 + "`f 0` 步触底"（abstract） | `ramp_tightness V` | `ramp V i = V − i`：从 `V` 严格下降恰 `V` 步到 `0`，每步降幅恰 1，同时满足 `StepDescent (ramp V) 1` |
| 抽象闭数值 | `descent_numeral_witness` | `ramp 3`：`3 → 2 → 1 → 0`（axiom-free） |

## 6. open 清单与缺失输入

- **open（1 条 `def : Prop`）**：`b148_wrapping_run_word_open` —— 存在真实一致对角词 + 非负端口电压势 + 严格下降 run 至底的词级存在性。未证成。
- **缺失输入（保持不变）**：B146 的 `b146_full_lower_bound_open`（`2 ≤ tailVoltageSlack` 全词级下界）仍 open；本文件给出的是 B146 窗口归纳所缺的**定量下降律**（单步 `c = 1` + 累积 + 触底），但不声称证明该 slack 下界。
- 本文件未证明任何 `Nat → Bool` 词级"非负单调端口电压势 + 长下降 run"的存在；"触底"结论仅对抽象层非负势成立。

## 7. 文件内部清单（22 条 theorem，全部打印）

word 层：`turnVoltageUpTo_succ_eq_of_right`、`turnVoltageUpTo_succ_eq_of_left`、`turnVoltageUpTo_succ_trichotomy`、`turnVoltageUpTo_succ_le_add_one`、`turnVoltageUpTo_succ_ge_sub_one`、`turnVoltageUpTo_descent_one`、`turnVoltageUpTo_descent_ge_one`、`turnVoltageUpTo_descent_not_zero`、`turnVoltageUpTo_descend_n`、`turnVoltageUpTo_descend_n_zero`、`word_descent_witness`、`word_descent_witness_black`。
抽象层：`descent_accumulate`、`descent_run_length`、`strict_run_hits_zero`、`cannot_descend_past_floor`、`ramp_zero`、`ramp_at_V`、`ramp_strict`、`ramp_stepDescent`、`ramp_tightness`、`descent_numeral_witness`。

GATE: EXIT=0 prints=22/22 axiomfree=1 open=1
