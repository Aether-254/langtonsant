# The one-sided read subshift is not sofic

Import `ReedShift`, namespace `LangtonsAnt.Pigment.Reed`.
`Chronicle.Physical` ranges over all initial boards. `Bounded` means
finite-support initial board, without a common support cap. The two
sets of infinite tapes have exactly the same finite prefixes
(`small_prefix`, `all_prefix`); this is not equality of the tape sets.

## Graph and infinite-run obstruction

An `Observer` has initial states, labeled edges and a predicate on
the infinite state and label sequence. `Tail` requires equivalence
under deleting the first state and first label together. Mark a state
live if it begins some winning continuation, ignoring any start-state
restriction. `Observer.prefixes` proves the NFA with those final states
recognizes precisely the prefixes of accepted infinite tapes. This
logical reduction requires no algorithm for liveness.

For any such observer covered by a finite list of m states,
`Observer.horizon` proves that whenever m<2^n, at length 16n+12 it
either admits an impossible prefix or misses a prefix of some
finite-support orbit. `Observer.witness` takes n=floor(log₂ m)+1
(with Nat.log2 0=0). The finite error is existential, not a promise
that arbitrary tail acceptance can be tested effectively.

Thus no such observer accepts all finite-support tapes while accepting
only physically possible tapes (`Observer.obstruction`). In particular,
there is no finite labeled-graph presentation of the full one-sided
physical tape set (`no_graph`), and neither tape set has a finite Büchi
or Muller presentation (`no_buchi`, `no_muller`).

## Shift

`subshift` gives closedness and surjectivity of the one-sided shift on
the full physical tape set. `fixed` rules out every fixed point by a
four-turn return. Even without a continuity assumption there is no
shift-commuting map from the full binary shift into these physical
tapes (`no_intertwiner`). The discovery-coordinate homeomorphism is
therefore not a shift conjugacy.

## Replay

Lean 4.36.0. Prebuild `QuiltMachine` with its transitive dependencies.
The four sources are in build order. No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c REED.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < REED.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 22
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

Of 22 reports, `Observer.shift` and `Observer.prepend` use no axioms;
the other 20 use only subsets of `propext`, `Classical.choice` and
`Quot.sound`.
