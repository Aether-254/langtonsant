# Zenodo v0.2 Four-Check Audit Report

- Generated: 2026-12-08T20:33:28
- Toolchain: Lean 4.36.0 (lean.exe)
- Workspace: `D:\langtonsant\scratch-codex\audit-v02`

## 1. Compilation

- `NonVacuityWitnesses.lean`: PASS (lean exit 0)

- `Audit.lean`: PASS (lean exit 0)

## 2. Axiom sweep (`#print axioms`)

- Theorems audited: 41
- All 41 theorems depend only on ['Classical.choice', 'Quot.sound', 'propext'] (or on no axioms).

### Axiom details

```text
A221.cnt_reverse -> ['propext', 'Quot.sound']
A221.ones_spin -> ['propext', 'Quot.sound']
A221.sgn_spin -> ['propext', 'Quot.sound']
A221.Width_spin_iff -> ['propext']
A221.parity_dichotomy_spin -> ['propext', 'Quot.sound']
A221.nonzero_defect_not_spin_matched -> ['propext', 'Quot.sound']
LangtonsAnt.A222.W0_spin_compatible -> ['propext', 'Quot.sound']
LangtonsAnt.A222.W1_spin_compatible -> ['propext', 'Quot.sound']
LangtonsAnt.A222.spin_compatible_app -> ['propext', 'Quot.sound']
LangtonsAnt.A222.W0_decomp -> (no axioms)
LangtonsAnt.S46Struct.crossing_balance -> ['propext', 'Quot.sound']
LangtonsAnt.S46Struct.layerCount_telescope -> ['propext', 'Quot.sound']
LangtonsAnt.S47Sum.sum_layerCount_eq_P -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.S47Sum.sum_layerCount_eq_twice_up -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.S47Sum.two_dvd_P -> ['propext', 'Classical.choice', 'Quot.sound']
BP66Witness44.orbit_covers -> ['propext']
BP66Witness44.minimal_period -> ['propext', 'Classical.choice', 'Quot.sound']
BP66Witness44.primitive -> ['propext', 'Quot.sound']
LangtonsAnt.Round70.mult_le_three_of_rank_le_two_nostart -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.Round70.honeway_after_of_rank_le_two -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.Round70.strip_escape3 -> (no axioms)
LangtonsAnt.Round70.mult_le_two_of_theta_forever_confined -> ['propext', 'Quot.sound']
LangtonsAnt.Round71.strip_chain_escape -> (no axioms)
LangtonsAnt.Round71.fig8_mult_le_two_of_forever_confined_no_reenter -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.Structural33Pot.no_drift_of_potential -> ['propext', 'Quot.sound']
LangtonsAnt.Structural33Pot.no_drift_one_four_of_depth_seven -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.Structural34Q1.no_drift_q1_of_depth_H0 -> ['propext', 'Quot.sound']
LangtonsAnt.Structural34Q1.q1_depth_bound -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.Structural35A3B.no_drift_a3b_of_depth -> ['propext', 'Quot.sound']
LangtonsAnt.Structural35A3B.a3b_depth_bound -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.seed_highway_witness -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.seed_certificate_witness -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.blank_highway_witness -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.blank_standard_witness -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontB_consistent_inhabited -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontB_drift -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontB_nonvacuous -> ['propext', 'Classical.choice', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontC_rank_blank12 -> ['propext', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontC_rank_le_two_witness -> ['propext', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontA_W0_spin_compatible -> ['propext', 'Quot.sound']
LangtonsAnt.NonVacuityWitnesses.frontA_W1_spin_compatible -> ['propext', 'Quot.sound']
```

## 3. Textual backdoor scan (comment-stripped)

Patterns: `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`.

- PASS `scratch-codex\audit-v02\NonVacuityWitnesses.lean`
- PASS `scratch-codex\audit-v02\Audit.lean`
- PASS `scratch-codex\persist-a-width\A221SpinSym.lean`
- PASS `scratch-codex\persist-a-width\A222Survivors.lean`
- PASS `scratch-codex\persist-b\S46Struct.lean`
- PASS `scratch-codex\persist-b\S47Sum.lean`
- PASS `scratch-codex\persist-bprime\BP66Witness44.lean`
- PASS `scratch-codex\persist-c\Round70NoStart.lean`
- PASS `scratch-codex\persist-c\Round70Escape.lean`
- PASS `scratch-codex\persist-c\Round71NonThetaConfined.lean`
- PASS `scratch-codex\persist-d\Structural33Pot.lean`
- PASS `scratch-codex\persist-d\Structural34Q1.lean`
- PASS `scratch-codex\persist-d\Structural35A3B.lean`

## Verdict: PASS

All four checks passed with zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`) and zero unsafe/extern backdoors.
