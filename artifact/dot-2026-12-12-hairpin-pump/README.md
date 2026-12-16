# A fixed-endpoint hairpin with unbounded exact clocks

Work in `LangtonsAnt.Bilateral.Hairpin.Pump`. The family is on
**finite-support** boards. For every natural number k, put
T = 21 + 4k, s = `init k` and r = `returning s T`, that is,
`reverseC (run s T)`. Reversal includes toggling the head cell;
r is not the same state as the ordinary terminal state.

* `family` proves `Fixed s T`. The ordinary start is (0,0), west;
  at time T the ordinary pose is (−6,−1), south. The outward tails
  `reverseC s` and `run s T` have certified read phases 3 and 81
  respectively. Both translate by (2,−2) per 104 outward steps;
  in a common forward time direction their velocities are opposite.
  In the **absolute** transverse coordinate −x−y the tails are
  confined to [−9,1] and [0,10], visiting every one of their eleven
  levels cofinally. Their separation is 9 and exactly two levels
  are shared.
* The **least** pose translation onset, minimizing over all positive
  periods and all drifts, is T from s and also T from r. The first
  canonical standard onsets are T+23 and T+101, respectively.
  The added delay is not padding from an already periodic tail.
* `stability` fixes arbitrary H : Int. At any two indices k,l ≥ H
  the ordinary initial states agree in pose and on every board cell
  with y < H **or** outside `Zone`. The same holds for their ordinary
  terminal states at their respective times. Only cells with y ≥ H
  and −5 ≤ x+y ≤ −1 can differ. `delayed` gives two such examples
  with clocks T,U satisfying N < T and T+N < U for arbitrary N.
  `unbounded` refutes any proposed natural upper bound for the
  clock depending only on these two displayed views together.

The proof inserts two short legs around a northwest translate of
a growing path. A distinct-site tape lemma realizes it and computes
the toggles. A finite mask comparison and closure under highway
translation keep the whole growing region invisible to both tails.
The final read in each time direction obstructs any earlier onset.

There is **no** equality of full boards asserted, no fixed global
support or black-count cap, and no exhaustive classification of
possible lengths at this separation. This construction does not
assume or settle eventual standardness for arbitrary finite starts.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with the compiled
`HairpinGap` from hairpin-separation and its dependencies. The script
rebuilds both local modules in a fresh directory and compares the
54 theorem axiom reports exactly.
