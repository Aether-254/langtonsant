# Indistinguishable fixed-endpoint clocks at prescribed ink

This is the symbolic padding adapter for hairpin-pump, in
`LangtonsAnt.Bilateral.Hairpin.Pump.Balance`.

Fix any integer H and the number M of initially black cells. The
constant number of off-bridge marks inherited from the two standard
masks is 24 (`bank_data`). For every natural index k with

    H ≤ k,     33 + 2k ≤ M,

the state `startAt k M` works simultaneously with all others at
these H and M. By `simultaneous`, each member:

* has exactly M black cells initially and M+3 at its own terminal
  time T = 21+4k, with exact duplicate-free support lists;
* realizes `Pump.Fixed`: poses (0,0) west and (−6,−1) south,
  outward phases 3 and 81, common 104-step outward drift (2,−2),
  transverse levels [−9,1] and [0,10] in −x−y, both least
  positive-period pose clocks T and first canonical clocks T+23
  and T+101. The second clock runs from `reverseC (run s T)`;
* shares the corresponding **ordinary** initial and terminal views
  with every other member: the poses and all board cells with
  y < H or outside `Pump.Zone` agree. All these initial and terminal
  supports have the **same exact bounding rectangle**
  [−M−10,5] × [−3,M+8]. Formally `Box` fixes all integer axis-
  aligned rectangle containment tests, not the complete support.

One remote common extreme point and a variable number of static
marks account for the padding. None of them is read on the bridge
or on either outward mask. Different k change the hidden cells and
the actual length of the bridge; they do not merely move the
clocks along already periodic tails.

`delayed_equal` allows arbitrary integer H and natural N. It supplies
a threshold B and two fixed clocks N < t and t+N < u for which the
matched examples exist for **every prescribed M ≥ B**. The threshold
may grow with H and N. Neither unbounded onsets at a single fixed
global ink budget nor equality of complete boards is asserted.

On this progression the least attainable worst-case absolute
error of a clock estimator observing the two views, counts and
boxes is exactly

    2 · max(0, floor((M − 33)/2) − max(H,0)).

Here `minimax` gives the matching endpoint obstruction and constant
midpoint estimator, using truncated subtraction. The empty and
singleton cases have zero cost by convention. Only this displayed
progression is used for the upper bound, not all finite boards or
all possible bridges.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinPump` and its dependencies. The script rebuilds both local
modules and compares the 53 theorem axiom reports exactly.
