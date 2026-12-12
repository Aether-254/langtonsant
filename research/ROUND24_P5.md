# ROUND24_P5 — A291WidthEightTenUniversal

md5: 8ff55936823b1cc5e2c6c6807a1b9af9

command:
  cd /root/langtonsant/scratch-codex/persist-a-width
  LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
  /usr/local/bin/lean -M1536 -DwarningAsError=true -o A291WidthEightTenUniversal.olean A291WidthEightTenUniversal.lean

EXIT: 0
WALL: 109.3 s (A290 dependency built separately first, EXIT=0)

prints (#print axioms, 21 audited constants):
  []                         -> 12 constants (the closed `decide` leaves, `atom_spinCompatible`, and the two open `def`s)
  [propext]                  -> 1  constant  (a291_n8_no_survivor_family)
  [propext, Quot.sound]      -> 8  constants (parametric/structure bundles and inherited spin facts)
  none report: Classical.choice, sorryAx, Lean.ofReduceBool, trustCompiler, or any custom axiom

axiom-free count: 12 / 21 audited (all others within {propext, Quot.sound})

n values (genuinely obstructed vs only witnessed):
  n=10 (M=5, odd):  GENUINELY obstructed.
      ∀ j, C6 ++ OddZeroRep j is CutAtM (2j+3) 3 AND ¬ SpinCompatible (oddHalfWidth (j+1));
      kernel `decide` witnesses at j=1,2,3 (half-widths 5,7,9). Root cause: A239/A225 odd-width parity cut.
  n=8  (M=4, even): NOT obstructed — only WITNESSED.
      SpinCompatible 4 holds (n8_1 and all 8 survivors). The obstruction is the single
      matched-non-SpinCompatible block C6 ++ B2 (defect (2,-2) != (0,0), one-state), plus
      a291_n8_no_survivor_family: the cut-location-2 family of the 8 survivors is empty.
  n=202 (M=101, odd): GENUINELY obstructed (inherited A290.no_spinCompatible_101).
  Negative control: SpinCompatible DOES hold at widths 2, 4, 100, so the ¬ results are non-vacuous.

open (declared as Prop, NOT proved):
  a291_general_width_open            : the universal width-ladder statement (∀ n, realizable iff 4|n).
  a291_cut_location_classification_open : every SpinCompatible block with no cut at 2 is survivor-plus-atoms.

Deliverable: scratch-codex/persist-a-width/A291WidthEightTenUniversal.lean
