# Nine-unit axial separation on every finite-support tail

This package supplies the two **numerical witnesses** for the symbolic
`BasinConeReport` packet. The public entry point is
`import BasinConeCertified`, namespace `LangtonsAnt.Basin.Cone`.
There is no need to configure a generated Lake target or modify
shared build settings.

## Statements

* `outside hf F T` for any finite-support initial state, finite
  list F and time T: there are **T≤i<j** with both head positions
  outside F on one common horizontal or vertical line, separated by
  **at least nine**. `after hf T` omits the exclusion list. The line
  and axis may depend on the chosen orbit, F and T. This is not an
  assertion of a bounded waiting time, consecutive visits, positive
  speed, or eventual standardness.
* `lower_checked : Closed 8 false`,
  `upper_checked : Closed 8 true`, and `checked : Checked` supply the
  two signed launch tests. `western_predecessor : Law` is their
  geometric consequence: on a finite-support orbit unbounded east
  with every column's vertical diameter ≤8, an occupied signed
  height y far enough east has a neighbor in the preceding column
  at a signed height ≤y+2. This is an occupancy statement, not a
  claim about which site was queried first. The turn rule is never
  reflected. See the symbolic packet for the full implications.
* These inputs can also discharge the `Cone.Closed 8 q` and
  `Cone.Checked` premises of the separate finite shelf packet.
  They do **not** discharge any of the stronger ten-unit
  `Cape.Barrier`, `Cape.Rebound` or `Cape.Channel.Checked`
  hypotheses. No optimality claim is made here.

## Rebuild and use

Use Lean 4.36.0 on PATH (checked with x86-64 Linux, Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Python 3.10 or newer,
Bash, GNU coreutils, diffutils, sed, awk and grep. First build the **symbolic**
`BasinConeReport` and its dependencies. From the repository root
with those modules in the release build:

```bash
lake build +BasinConeReport
prior="$PWD/.lake/build/lib/lean"
out="$(mktemp -d)"
bash path/to/this/check.sh "$prior" "$out"
export LEAN_PATH="$out:$prior"
cat > "$out/Example.lean" <<'LEAN'
import BasinConeCertified
open LangtonsAnt
#check Basin.Cone.outside
example : Basin.Cone.Checked := Basin.Cone.checked
LEAN
lean -j1 -M1470 -DwarningAsError=true "$out/Example.lean"
```

For a direct dependency build, instead set `prior` to its absolute
colon-separated LEAN_PATH containing the strictly built
`BasinConeReport` and all its prerequisites. Keep `out` for subsequent
imports. The script requires it to be empty, emits generated sources,
checked products and logs there, and never writes to this package or
a shared Lake configuration.

## Integrity and resources

* `SHA256SUMS.txt` pins this package. The untrusted generator emits
  20 Lean modules (189,442 bytes). `Order.txt` lists imports in
  dependency order. `Generated.sha256` covers all generated sources
  sorted by filename. `signed80.sha256` and `signed81.sha256`
  independently pin their two disjoint groups. `program.sha256`
  covers the full order, including wrapper and generated axiom audit.
* The lower group has 546 distinct returned masks, 28,951 simulated
  transitions and 265 slices in 13 proof modules. The upper group
  has 180 masks, 6,916 transitions and 63 slices in 3 proof modules.
  Each group also contains a data module and an aggregate proof.
  The programs may choose where to stop, but the Lean interpreter
  checks every individual transition and terminal condition, including
  exact matching of both current ink and occupied-site evidence.
* `audit_cone.py` reconstructs the audit source, checked against
  `Audit.sha256`. Each of the 338 theorem reports, including all six
  exported wrapper results, is checked for exact name and order and
  for dependence on at most `propext`, `Classical.choice` and
  `Quot.sound`. `Expected.txt` pins the count and normalized hash.
* Strict serial checks use `-j1 -M1470 -DwarningAsError=true`.
  Across the accepted generated modules, wrapper and audit,
  measured cumulative CPU time was ~46.70 seconds and peak child
  RSS 1415140 KiB. Checked products occupied about 3.57 MiB,
  excluding prerequisites. Allow at least 1.5 GiB of available RAM
  for this serial process and 30 MiB of scratch space beyond the
  dependencies. Measurements are observations, not guarantees;
  wall time varies with host and shared queues.
