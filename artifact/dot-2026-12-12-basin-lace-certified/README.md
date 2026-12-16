# Shorter clean windows for the eight-rate estimate

Import `BasinLaceCertified`, namespace `LangtonsAnt.Basin.Lace`. This
packet discharges both sets of numerical premises in the symbolic
Lace results. The short rates use `Lace.checked`, not the Oct tables;
the new eight-rate conclusions combine that with `Oct.checked`
from the separate checked Oct package.

## What is proved

* With start strictly west of X and x≥X initially white,
  `first : Rule 5 5 6` says that x ≥ X+5 at the observation
  endpoint pays ≥6k distinct sites in the first k columns for some
  1≤k≤5. Similarly `second : Rule 7 7 7` pays ≥7k for some 1≤k≤7
  from x ≥ X+7 at the endpoint. More precisely the test uses x at the final
  observation time, and proves the assertion for any list covering
  all queries before that time. One may choose first arrival as the
  observation time and take the list of distinct queried sites.
* For an **arbitrary initial board**, let V count the sites queried
  in the N moves (the terminal pose is not a query), D be the maximum
  absolute coordinate difference, and Q count distinct projections
  of initially black queried sites onto the chosen dominant axis.
  `endpoint` gives **8D ≤ V + 31Q + 32** for net displacement.
  `diameter` gives **8D ≤ V + 31Q + 62** for any two poses through N.
  The `any_window` measurement restarts the coloring at the beginning
  of that window and uses all distinct initially black discoveries in
  place of Q.
* On a positive-period translating tail, with M the maximum absolute
  component of the drift and K the steady distinct-query gain per
  period, `exact_mask` and `by_runs` give

      8M ≤ K + A₁ + 2A₃ + A₅ + A₇ + A₁₂ ≤ K + 6q + 25f.

  Here q counts marked residues of initially black discoveries on
  the chosen signed axis, f starts of runs, and Aₙ distinct starts
  of cyclic width-n windows meeting a mark. With C the steady
  initially black discovery gain, `discovery` gives **8M ≤ K + 31C**.
  These are necessary estimates for translating tails, not a proof
  that such tails exist. The finite-support slope remains eight;
  these are improvements to intermediate horizons and arbitrary-
  background costs.

## Replay

Use Lean 4.36.0, Python ≥3.10 and Bash. First build the symbolic
`BasinLaceReport` and its dependencies, plus `BasinOctCertified` in
its own fresh output directory as documented in the Oct packet.
Then, with those paths available:

```bash
prior="$oct_output:$symbolic_path"
out="$(mktemp -d)"
bash path/to/this/check.sh "$prior" "$out"
export LEAN_PATH="$out:$prior"
# import BasinLaceCertified in a downstream Lean file
```

Use absolute paths; the output directory must be empty. The three
small tree modules are shipped in full. The deterministic generator
must reproduce them byte-for-byte before replay. Across both
parities they comprise 217 rows, 4,805 transitions and 67 kernel
slices. The first module also checks both short moat conditions.
Every accepted table is justified by Lean, not by the generator.

The wrapper includes an ordered axiom audit of all 95 declarations.
The checker verifies each name and the allowed axiom set (at most
`propext`, `Classical.choice`, `Quot.sound`), and compares its
normalized output fingerprint. The three modules and wrapper run
serially with `-j1 -M1470 -DwarningAsError=true`. On x86-64 Linux,
these checks used 8.36 CPU seconds in all and peak RSS 1,443,176 KiB.
Allow ≥1.5 GiB process memory excluding other concurrent jobs.
