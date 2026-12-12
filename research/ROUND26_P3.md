# ROUND26 P3 — 精确缝层计数律 `whiteSouthOnLayer(B+1) = upDepartures(B)`（Front B，Best-of-N 路线 B2，定量计数/通量）

## 1. 交付物

- **Lean 模块**：`scratch-codex/persist-b/S92SeamCountingLawSharp.lean`
- **行数**：401 行
- **md5（前后一致）**：`b9050fb9e5a009256c829c0aa5654321`
  - 编译前 `b9050fb9e5a009256c829c0aa5654321`
  - 编译后 `b9050fb9e5a009256c829c0aa5654321`（`lean -o` 只写 `.olean`，源文件在编译期间不变）
- **编译命令**（未跑 `lake build`，未触碰 `SingleBlackEarly` / `SingleBlackFull`）：

```
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
cd /root/langtonsant/scratch-codex/persist-b && /usr/local/bin/lean -M1536 -DwarningAsError=true -o S92SeamCountingLawSharp.olean S92SeamCountingLawSharp.lean
```

- **EXIT**：`0`
- **wall**：`≈ 0.99 s`（`-M1536 -DwarningAsError=true`，复跑稳定）
- 无 warning（`-DwarningAsError=true` 下任何 warning 都会失败），无 error。

## 2. 结论（直接回答任务）

**把 S89 的缝层识别升级为精确计数律：对 span-6 residual 词，缝层 `botLayer + 1` 上的白 `S → W` 相位数精确等于底层的向上离场数，且上界为 `m`、在 `BotOccupied` 下精确等于 `m`。**

- **`s92_whiteS_B1_eq_bot_up`（★ 精确缝计数律）**：`whiteSouthOnLayer P w (B+1) = upDepartures P w (B)`。这是"精确值（不是不等式）"的核心：缝层的白 `S → W` 计数（即 `rS(B+1)`）与底层的向上离场数（即底层相位数）**恒等**。证明链：`s92_seam_crossing_balance`（切面通量守恒 `up(B) = down(B+1)`）+ `s92_down_B1_eq_whiteS`（偶层 `B+1` 上向下的唯一形态是白 `S → W`）。
- **`s92_visit_B1_exact`（★ 缝层相位数的精确值）**：`visitCountOnLayer P w (B+1) = upDepartures P w (B) + upDepartures P w (B+1)`（层表正规形 `n_ℓ = u_{ℓ-1} + u_ℓ` 取 `ℓ = B+1`）。结合 `s92_visit_B1_eq_whiteS_add_upB1`：`visit(B+1) = whiteSouthOnLayer(B+1) + upDepartures(B+1)`。
- **`s92_whiteS_B1_le_m`**：`whiteSouthOnLayer(B+1) ≤ m`（`S42.botPhases_length_le_m` 给出底层至多 `m` 相）。
- **`s92_whiteS_B1_eq_m_of_botOccupied`（★ 锐化精确值）**：在 `S42.BotOccupied m P w`（底层占据全部 `m` 个 lane）下 `whiteSouthOnLayer(B+1) = m`。

**未闭合缝（诚实）**：`s92_seam_unconditional_open` 仍 open。由本文件的计数律，缝的 `S → W` 计数恰为 `upDepartures(B) = visitCountOnLayer(B)`，在 `BotOccupied` 下钉为 `m`；完整论证仍需补充 (a) `S42.BotOccupied`（底层 lane 饱和）与 (b) `BP130.BottomSheetDisplacement` + 运行的 stable-time 单调性（与 S89 归纳出的同一缺失输入）。

## 3. 层级分离（schema 通胀自检）

- **WORD 层（`Nat → Bool`）**：§1–§5 全部是真实词 `w` 上的结论（`upDepartures` / `downDepartures` / `visitCountOnLayer` / `whiteSouthOnLayer` / `blackNorthOnLayer`），用 `S46Struct` 层表正规形 + `S42` 底层 lane 注入 + `BP127` residual 前沿（`Branch3B6UpperGate` 的 `N → W` 只在 `B+5`）+ 偶层刚性（`inDir_horizontal_eq`）证得。无 `decide` 墙、无 `native_decide`。
- **开放层**：`s92_seam_unconditional_open`（唯一 `def : Prop` 开放义务）——`m ≥ 3` 的 span-6 residual 走廊中缝无条件成立。**未证成、未假设**。
- 未把任何 `def : Prop` 计账定义冒充定理；`turnOnLayer`/`whiteSouthOnLayer`/`blackNorthOnLayer` 是纯计数定义（不是开放目标）。

## 4. 公理集 / printed / total

- **公理集** ⊆ `{propext, Classical.choice, Quot.sound}`；实测只出现 `[]`、`[propext, Quot.sound]`、`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`、无 `native_decide`、无 `unsafe`、无 `implemented_by`。
- **printed/total**：`12 / 12`（11 条 `theorem` + 1 条 `def : Prop` 均 `#print axioms`；开放 `def : Prop` 单独计账为 open）。
- 明细：
  - `[]`（axiom-free，**1** 条）：`s92_arithmetic_witnesses`。
  - `[propext, Quot.sound]`（**2** 条 theorem + 1 条 def）：`s92_seam_crossing_balance`、`s92_visit_B1_exact`、`s92_seam_unconditional_open`（def）。
  - `[propext, Classical.choice, Quot.sound]`（**8** 条）：`s92_down_B1_eq_whiteS`、`s92_whiteS_B1_eq_bot_up`、`s92_bot_up_eq_visit`、`s92_visit_B1_eq_whiteS_add_upB1`、`s92_bot_phases_le_m`、`s92_whiteS_B1_le_m`、`s92_whiteS_B1_eq_m_of_botOccupied`、`s92_std_highway_witness`。

## 5. 非空虚证人

- **`s92_std_highway_witness`**：`TwoCellDiagonal.stdHighwaySE`（`P = 104`，`m = 2`）是真实 `ConsistentWord` 且 `wordDrift = diagDrift 2`，故包围词类（一致对角词）**非空**。**注意**：这不是 `m ≥ 3` span-6 residual 走廊的证人（该走廊 open），只是词类非空虚。
- **`s92_arithmetic_witnesses`**：闭数值算术证人（`(1:Int)+1=2`、`((1:Int)+1)%2=0`、`(0:Nat)+1=1`、`(3:Nat)≤3`、`(2:Int)-1=1`、`(1:Int)+-1=0`），axiom-free（`[]`）。
- **紧性说明**：`s92_whiteS_B1_le_m` 的取等条件即 `s92_whiteS_B1_eq_m_of_botOccupied`（`BotOccupied`），故上界 `m` 是紧的（在 lane 饱和假设下达到）。

## 6. open 清单与缺失输入

- **open（1 条 `def : Prop`）**：`s92_seam_unconditional_open` —— `m ≥ 3` 的 span-6 residual 走廊中 `seam_single_nonwrapping_run` 无条件成立。未证成。
- **缺失输入（保持不变，与 S89 相同）**：
  - (a) `S42.BotOccupied m P w`（底层占据全部 `m` 个 lane；等价于 `visitCountOnLayer(B) = m`，见 `S43.botOccupied_iff_botPhases_eq_m`）。本文件已给出 `BotOccupied ⟹ whiteSouthOnLayer(B+1) = m`，但未证 `BotOccupied` 本身。
  - (b) 底片运行长度 / 位移律 `BP130.BottomSheetDisplacement`（`wordPos e = wordPos u + (0,-1)`）＋运行的 stable-time 单调性。
- 本文件未证明任何"缝无条件成立"或"存在 span-6 residual 词"；`m ≥ 3` 的 residual 词存在性保持 open（与 S89/S91 一致）。

## 7. 文件内部清单（11 条 theorem + 1 条 open def，全部打印）

定理：`s92_seam_crossing_balance`、`s92_down_B1_eq_whiteS`、`s92_whiteS_B1_eq_bot_up`、`s92_bot_up_eq_visit`、`s92_visit_B1_exact`、`s92_visit_B1_eq_whiteS_add_upB1`、`s92_bot_phases_le_m`、`s92_whiteS_B1_le_m`、`s92_whiteS_B1_eq_m_of_botOccupied`、`s92_std_highway_witness`、`s92_arithmetic_witnesses`。
开放 def：`s92_seam_unconditional_open`。

GATE: EXIT=0 prints=12/12 axiomfree=1 open=1
