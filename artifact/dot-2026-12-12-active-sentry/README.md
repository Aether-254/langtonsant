# Recurring fully charged phases force every tested read

Work in `LangtonsAnt.Bilateral.Active.Sentry`. At the first
saturated cap K, take the finite menu, uniform lag L and period
cutoff from ActivePlateau. A source is all-low if at **every**
snapshot at most K currently black sites will be queried, counting
lag zero. No finite support assumption is needed.

* `frequent` gives W>0 and S, common to all all-low sources.
  In every W-slot interval beginning at or after L, some lag j
  has exactly K future-active sites, all of them already queried
  in [j,j+S). The common deadline uses the whole finite menu and
  its translating cycles. The frequency uses the uniform block
  exclusion at K−1.
* `force`: start at such a charged snapshot. A competitor
  matching its first S reads with ≤K visible marks through
  a horizon Q≥S matches **all Q reads**. Crop the competitor at Q;
  the first S reads already spend K, so ActiveVisible's equality
  case fixes the crop's entire read tape.
* `propagate`: suppose an input matches the first B reads of an
  all-low source, B≥L+W+S. At every lag j<n of the input test
  whether at most K sites black at j are queried in the next
  min(M,n−j) positions, M≥W+S. Success forces agreement through
  the whole length n. For each next query t≥B choose a charged
  lag in [t+1−W−S,t+1−S); then j+S≤t and t+1−j≤min(M,n−j),
  even for t=n−1.
* `unique`: any two all-low sources agreeing for B reads have
  the same complete future read tape. This does not identify
  their total boards or imply that the original input is all-low
  merely from a finite test.

The constants are existential. Use Lean 4.36.0 with
`bash check.sh "$LEAN_PATH"` and compiled `ActiveDeadline`,
`ActivePlateau` and their dependencies. Both modules are rebuilt
and all 19 theorem axiom reports compared exactly.
