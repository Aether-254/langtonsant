# Spatial footprint of a width-ten frontier replay

`footprint_sound` links the computed stopping outcome, elapsed time,
furthest x-coordinate and still-pending positions to the actual dynamics.
`goNatCap_eq_capCheck` is an exact refinement for paired Nat replay.

If every nonseed launch in a timed roster has horizontal footprint at
most c, the finite-width-ten crossing threshold drops from X+220 to
X+c+2. The parity-free span-eleven rectangle needs only X+c+4. The
diameter and oscillation versions do not require a supplied level offset.
These are kernel-checked implications.

An independent executable count of all active lanes found c=9 for
nonseed outcomes. The corresponding full cap computation is separate
from the already-complete width-ten roster proof. The full 922-chunk cap proof was subsequently checked in the kernel;
see the sibling [short-window package](../dot-2026-12-12-short-window/).

To verify the semantic modules alone and optionally run the proof, first
build the published certified-width-ten package in a dedicated work
directory. Then run:

```sh
bash artifact/dot-2026-12-12-footprint/check.sh /absolute/certified-workdir
bash artifact/dot-2026-12-12-footprint/check.sh /absolute/certified-workdir --full
```

The second command checks 922 independently split proof chunks and the
final conditionality-free short-rectangle theorem. It can resume from
the same unchanged dependency and generated proof files.
