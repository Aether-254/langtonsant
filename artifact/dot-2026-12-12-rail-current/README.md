# Exact phase and lane currents on diagonal seams

The entry module is `CurrentRails`. These are necessary identities
for cyclic consistent words with nonzero diagonal drift (k,−k).
They do not assume the word is primitive, impose a small period
on the general identities, or assert that any new word exists.

## Physical cut convention

Write t = x+y and let B(t) be the number of steps from t to t+1
in a complete period. The reverse count is the same. Given a
weight on phases, J(t) is the total weight of departures from t
towards t+1 minus the total weight of arrivals into t from t+1.
The next-phase permutation includes the wrap through phase zero.

* For weight x, J(t+1)−J(t) is (−1)^t B(t) modulo k.
* For weight k·i−P·x, J(t+1)−J(t) is exactly
  (2k−(−1)^t P) B(t).
* Let M count north plus east departures strictly below t, and A
  count east minus north there. Thus A is the alternating B sum
  below t, positive on even levels, and equals k at the top.
  The two currents at t are A modulo k and 2kM−PA exactly.

These identities and their two-cut versions are in
`LangtonsAnt.OddTransit.Current` (`x_step`, `clock_step`,
`x_seam`, `clock_seam`, `profile`, `full`).

## Single transit pair

If t has just one upward through U and one downward through D,
all bounces cancel. With [U<D] the zero-or-one wrap indicator,
`Current.paired` proves simultaneously

    U + [U<D] P = D + 2 M,
    x(U) − x(D) + [U<D] k = A.

This applies at either parity given `Current.Pair`. In particular,
every low interior odd row with a `Ray.Roster` satisfies the
hypotheses. Consecutive rosters obey `lane_law` and `score_law`.

## Wall-relative API

For `w` a `RankPorts.WideWord`, `RankPorts.Triad.Word` or
`RankPorts.Vault.Word`, use

    w.current_align s hd q
    w.current_clock s hd q

where `hd : d ≤ w.span` and `q : OddTransit.Ray.Roster w.P w.read
(w.layerAt s d)`. The total mass and bucket counts are measured
strictly before depth d, not including the next outgoing cut.
The lower wall has s=false. The formulas use the actual cyclic
phases, not relabeled, padded or compressed clock values.

* Two lanes: `q.align=true ↔ w.mass s d % 2 = 1`.
* Three lanes, both orientations:
  `q.align=true ↔ ((w.cost s d true:Int) − w.cost s d false)%3 = 1`.
  Moreover `w.current_rails s hd q` obtains the exact upward rail
  by adding this signed difference to the downward rail modulo 3.
* In `current_clock`, the lower excursion runs D to U; the upper
  excursion runs U to D. Each takes twice the corresponding prefix
  mass. The lifted horizontal coordinate difference is horizontal
  minus vertical for the lower wall, vertical minus horizontal for
  the upper wall.

The raw moment, transit and bucket formulas have no width or
period cap. Only the adapter for the existing `Triad.Word` also
carries that type's period restriction; `Vault.Word` has no such cap.

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` here
with the compiled prerequisites on the absolute search path. The script
checks the hashes, compiles the files in
order, and audit the public theorem axioms. No new numerical
certificates or unverified solver outputs are needed.
