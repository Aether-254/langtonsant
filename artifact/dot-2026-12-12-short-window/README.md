# Kernel-certified short rectangle detector (13-column advance)

All 922 footprint chunks and their final composition were checked
with `decide +kernel` on Lean 4.36.0. For the canonical width-ten roster,
every nonseed east-side replay stays within nine additional columns.
The final audit reports only standard Lean axioms. The actual compiled
proof, not just the executable footprint measurement, is used here.

* A finite fresh rectangle of span eleven now needs an eastward advance
  of just thirteen columns rather than 222, with no parity or assumed
  future confinement. The whiteness and observation guard hypotheses
  of the rectangle theorem still apply.
* `standard_iff_detector_thirteen`: eventual standard behavior is
  equivalent to acceptance of some finite observation by
  `detectWindow s 8`. The parameter 8 plus the five-column overhead
  gives the 13-column advance.
* `nonstandard_thirteen_column_gap`: a nonstandard passage through
  the stated fresh rectangle must sample two transverse levels
  differing by at least twelve.
* `conjecture_iff_detector_thirteen`: the **general conjecture remains
  open**; it is equivalent to proving this smaller detector accepts
  every finite input at some time.

After verifying the original certified-width-ten package in a dedicated
work directory, reproduce this proof with Lean 4.36.0:

```sh
bash artifact/dot-2026-12-12-short-window/check.sh /absolute/certified-workdir
```

The reproducible proof generation and bounded parallel verification are
in the sibling footprint package. The manifest records the verified
source/product digests of the final generated proof.
