# Count completions in large squares without scanning the square

Import `LassoCensus` in namespace `LangtonsAnt.Oblique.Clock.Lasso`.
Supply u and w prescribing the infinite read stream u followed by
repeated w. P=|w| must be positive for realizability.

`quickMenu u w R` returns exactly the endpoints of the interval of
attainable counts of distinct initial black sites for radius R
about the initial head, or none when there is no realization.
`quick_eq` agrees with the direct `menu` for **all inputs**;
`quick_spec` is the exact semantic criterion. No guess about the
pose, primitive period, or shortest transient is required.

## Why the scan is bounded independently of R

For a realizable lasso let V(R) count the distinct sites ever
visited in the initial square, v the drift of the periodic part,
S=‖v‖∞ and J=`threshold u w`. The latter is obtained from the
observed radius of the first |u|+P positions and the coordinate
gaps of v, as in `FreshVolume`.

* `Source.increment` identifies the spatial increment with the
  number of newly discovered sites per late period.
* `bounds`, `recurrence`, `growth` prove V(R+kS)=V(R)+kδ for
  every R≥J and k≥0, with 0<S≤‖v‖₁≤δ≤P.
* `spare_growth` gives the exact corresponding quadratic formula
  for unvisited sites, hence the free entries in the count interval.

The largest radius needed by `exactVolume` is J+S: compute the
increment once and reduce the requested radius by division with
remainder. Only integer arithmetic then involves the potentially
huge input R. This is an exact count, not a way of materializing
an unbounded number of output marks at constant cost.

Run `bash check.sh` for manifest verification, a fresh Lean 4.36.0
replay, the axiom audit and the large-radius smoke tests.
