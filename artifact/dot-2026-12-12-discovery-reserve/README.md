# A six-unit discovery charge with an opening reserve

Import `SnowHail`, namespace `LangtonsAnt.Oblique.Clock.Snow.Hail`.
Counts are for sites queried before time n. V(n) counts distinct
sites; W(n) counts distinct sites initially white. No support
restriction is used for the first inequality.

* `direct`: 6W(n) ≤ 3n + V(n) + 11 for every coloring.
* Thus 5V(n) ≤ 3n + 6B + 11 whenever B entries cover the initial
  black sites (`finite`). A black site not yet queried need not be
  charged in the first inequality.
* `all_windows`: for any start T and length n, 6ΔW ≤ 3n + ΔV + 13,
  where ΔV=V(T+n)−V(T) and similarly for W.
* With finite support, eventually all later windows satisfy
  5ΔV ≤ 3n+11, without a translation assumption. This improves
  the late-window constant in `SnowGate`, not its limiting slope.

## The exceptional head return

An old black query with no earlier positive-time visit can occur
only on the first positive return to the initial head. The proof
establishes uniqueness without assuming a return. Ordinary rows
keep a two-unit reserve if this exception is still ahead. This
auxiliary, noncomputable potential is used only in the proof.

The first five opening rows retain the complete initial tape and
have credits 11, 9, 7, 5, 3. Leaving them early funds the reserve.
After four consecutive initial white discoveries the head has
returned, and no reserve is needed for later times. The kernel
checks the opening and ordinary transitions in a single 94-row
table. Fresh black queries and old black queries are distinct,
and the exceptional case has its own transition.

Run `bash check.sh` for manifest verification, a clean replay
with Lean 4.36.0 and the axiom audit.
