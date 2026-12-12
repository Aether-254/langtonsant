# Verified two-step replay and physical witnesses for width-ten strips

The column and its eastern suffix are represented separately. The
`pair_step` lemma proves exactly which two bits are toggled by one vertical
and one horizontal step and preserves the untouched eastern suffix. Its
wall bounds explicitly cover the intermediate vertical step.

The first-stop reference checker now also supplies a concrete witness
for a west return, including heading, position, height, and proof that its
western neighbor column was not written. A wall outcome is impossible
under confinement, and the seed outcome witnesses an actual seed state.

`goNat_eq_go` proves that a Nat-based, two-at-a-time executable is an
exact refinement of the reference checker, including timeouts and final
positions. Use `goNat_atLaunch` for east entries. The paired budget 217
corresponds to the old fuel 435. These are verified checker components,
not a kernel proof of acceptance of the large closure.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-paired-replay/check.sh`.
