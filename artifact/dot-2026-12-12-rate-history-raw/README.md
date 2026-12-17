# Detecting a standard highway with arbitrary raw observers

Import `ClipRecognition` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip`). Replay
with `bash check.sh PATH` supplying **ClipPrice**, **ClipSaturation**,
**RibbonHamming** and dependencies. This lightweight layer is
parameterized by `Ribbon.Routes`; the independently checked
`Ribbon.routes_verified` in RibbonVerified supplies it. No numeric
certificate is re-run or assumed silently.

Let z be any fixed initial thresholds enclosing the initial ink.
The raw observer p, even if it misses the ink or head, is unrestricted.
Let E be its actual Hamming error over the **n departures**
[t,t+n) against a phase j. Coordinates are those of Ribbon: a mark
at i means (j+i) mod 104 is one of 0,14,47,57. Define

    B(e) = min(312e + 3018, 520e + 2441).

## A positive finite test

`raw` uses e = E + gap(anchor,z), a correction independent of p.
`targeted` uses e = E + the number of raw marks at target 1s lost by
clipping p to hull(p,z). `detect` accepts any proved upper bound e
on the clipped error. If B(e) ≤ n, all three give a witness r:

1. r+464 ≤ B(e), (j+r) mod 104 = 0. The **clipped** clock matches
   the specified phase at every relative offset i≥r.
2. The physical standard highway starts from t+r+426, strictly
   **inside** the comparison window.
3. The **original** raw clock matches at every relative offset
   i≥r+529. Its guaranteed onset can be **outside** the window,
   though at most 65 ticks past the exclusive endpoint t+n.

`late_raw` gives one H depending only on s,z, not on p,j,n. For
t≥H one may use e=E with the original clock matching already from r.
The theorem does not give a computable H. For nonstandard
trajectories, `rates` and `late_rates` give the contrapositive
upper bounds on all tested lengths.

## Quantifiers

`phase_iff` holds for fixed p,t,j: some n passes the corrected test
iff the raw clock eventually matches in that literal phase.
`raw_iff` gives the existential standardness criterion. For finite
support, `margin_iff` and `near_iff` characterize standardness
even when **p, t and j vary independently from trial to trial**:
either unbounded n−312E or arbitrarily small E/n on arbitrarily
long comparisons is equivalent to a standard diagonal tail.
Conversely, on a standard orbit, each fixed observer and desired
phase allow arbitrarily late starts with zero errors at all lengths.
Nothing here proves every finite orbit attains a successful test.
