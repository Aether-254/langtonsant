# Checked eight-rate launch tables

This package supplies the missing **numerical witnesses** for the
symbolic packet `BasinOctReport`. The public entry point is
`import BasinOctCertified`, namespace `LangtonsAnt.Basin.Oct`. The
generator and its enumeration are *not* trusted by Lean. There is
no need to configure generated module globs or modify a Lake build.

## Conclusions

* `checked : Checked` discharges the seven split forms in both
  parities, and each contiguous six- and seven-height test in both
  parities. `local_block` assumes start strictly west of X, all
  x≥X initially white, and x at time N at least X+12. For any list
  covering the queries before N, some first k columns (1≤k≤8)
  contain at least 8k entries. Use the distinct-query list for
  **8k distinct visited sites**. The terminal position is not
  counted as a query.
* `floor`, `rate`, `pays`, `survey_rate`: a positive-period
  translating tail from a finite-support start has steady P-step
  distinct-query gain K ≥ 8M, where M is the maximum absolute drift
  component. This also lower-bounds the number of occupied classes
  modulo the **whole** drift vector, not just a primitive direction.
* `endpoint`, `diameter`: for an arbitrary background write V for
  the number of distinct queried sites before N, D for the maximum
  coordinate difference in absolute value, and Q for the number of
  distinct projections of initially black queried sites on the
  chosen dominant axis. For the two endpoints, 8D ≤ V + 37Q + 38.
  For any two poses through time N, 8D ≤ V + 37Q + 74. The
  `any_window` version measures the coloring at the window start,
  with all distinct initially black discoveries in place of Q.
* `limit`, `exact_mask`, `by_runs`: with unrestricted background
  and the same positive-period assumption, 8M ≤ K + A₁ + 2A₃ +
  2A₉ + A₁₂ ≤ K + 6q + 31f. Here q and f count marked residues and
  starts of marked runs on the selected axis; Aₙ counts cyclic
  width-n windows meeting a mark. See the symbolic packet for exact
  definitions and the nonoverlapping block and cyclic arguments.

These are necessary bounds, not existence or uniqueness results
for the standard highway.

## Rebuild and use

Use Lean 4.36.0 on PATH (checked with x86-64 Linux, Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Python 3.10 or newer,
Bash, GNU coreutils and diff. First build the **symbolic**
`BasinOctReport` and its dependencies. From the repository root
with those modules in the release build:

```bash
lake build +BasinOctReport
prior="$PWD/.lake/build/lib/lean"
out="$(mktemp -d)"
bash path/to/this/check.sh "$prior" "$out"
export LEAN_PATH="$out:$prior"
cat > "$out/Example.lean" <<'LEAN'
import BasinOctCertified
open LangtonsAnt
#check Basin.Oct.rate
example : Basin.Oct.Checked := Basin.Oct.checked
LEAN
lean -j1 -M1470 -DwarningAsError=true "$out/Example.lean"
```

For a direct dependency build, instead set `prior` to its absolute
colon-separated LEAN_PATH containing the strictly built
`BasinOctReport` and all its prerequisites. Keep `out` for subsequent
imports. The script requires it to be empty, emits generated sources,
checked products and logs there, and never writes to this package or
a shared Lake configuration.

## Integrity and resource record

* `SHA256SUMS.txt` pins the package. The generator writes exactly
  77 Lean modules (843,951 bytes) in `Order.txt` order. A sorted,
  complete source manifest `Generated.sha256` pins them independently.
  The 4,140 returned rows (245 split-form, 3,895 contiguous) cover
  101,348 simulated transitions in 798 check slices. Successful
  membership tests require exact masks. Every numerical proposition
  uses kernel reduction or composition of smaller checked statements.
* `audit_oct.py` reconstructs the complete audit source and checks
  it against `Audit.sha256`. Every one of the 858 theorem reports,
  including the aggregate wrapper, is checked for name, order and
  dependence on at most `propext`, `Classical.choice`, `Quot.sound`.
  `Expected.txt` pins its count and normalized output hash.
* Strict serial checks use `-j1 -M1470 -DwarningAsError=true`.
  Across the accepted generated modules, wrapper and audit, the
  measured cumulative CPU time was about 107 seconds and peak child
  RSS 1,328,476 KiB. The products occupied about 16.4 MB, excluding
  prerequisites. Allow at least 1.5 GiB available RAM for the serial
  process and 40 MiB of scratch space in addition to dependencies.
  Wall time depends on the host and shared queues; the measurements
  are observations, not guarantees.
