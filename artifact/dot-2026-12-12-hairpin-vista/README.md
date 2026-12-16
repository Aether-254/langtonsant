# How much of a padded hairpin actually has to be visible?

This sharpens `HairpinBalance` in
`LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista`. Fix an initial
black count M and take the **entire** family `startAt k M`,
33+2k ≤ M. It has physical onset T = 21+4k at both ends (the
backward clock starts at the reversal of the terminal state).
Observations here are of **ordinary** initial and terminal states,
at 0 and at each member's own T, with no time labels.

By `Balance.stocked` and `Balance.rectangles` these states have
counts M and M+3, respectively, common poses at corresponding ends
and the same exact box [−M−10,5] × [−3,M+8]. The enclosing box and
counts may be known. We consider two displays:

* `Visible H`: cells with y < H or outside `Pump.Zone`;
* `Shell M W`: the W outermost integer layers at **all four edges**
  of this box, including the exterior (which is white). W=0 shows
  just the exterior.

These displays are not the same set. But for H = W−3 they induce
the same equivalence relation on this family, even if both displays
are supplied together. `threshold` and `shell_threshold` show
that initial displays of k,l agree iff

    k = l   or   (W ≤ k+5 and W ≤ l+5).

The identical criterion holds for the terminal displays separately.
A distinguishing cell for k < l and W > k+5 is (−6−k,2+k).
In fact `readout` shows that on the ray (−6−i,2+i) the initial
board is black precisely at i=k, whereas the terminal board is
black precisely at i<k. Visibility of the ray samples below H is
sufficient for **distinguishing**; the converse for entire frames
requires proving agreement also at the high and side edges.

Set u = (M−33)/2 and d = W−5 (natural subtraction and floor),
or d = max(0,H−2) for `Visible H` at arbitrary integer H.
The minimum worst-case absolute error for estimating T is

    2 · max(0,u−d).

This is `full_minimax` for the explicit `Access` hypothesis, with
`visible_minimax`, `shell_minimax` and `combined_minimax` as
instances. The lower bound allows both endpoint displays, poses,
counts and boxes; the upper bound scans only terminal ray cells
i < d. Values below d are identified exactly; otherwise the
midpoint for [d,u] is optimal. `exact_iff` includes the vacuous
M < 33 and singleton cases; for u > 0, W = u+5 layers are necessary
and sufficient. No optimality on other finite boards, no decision
procedure for arbitrary clocks and no fixed-count unbounded-delay
claim is intended.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinBalance` and its dependencies. The script rebuilds both
modules and checks all 34 theorem axiom reports exactly.
