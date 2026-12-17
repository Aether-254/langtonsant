# Finite lookahead: an exact minimum and the full equality case

In `LangtonsAnt.Bilateral.Active.Visible`, `dots s M` lists without
duplication the sites that are **black now** and queried at one
or more lags in [0,M). A repeated query does not count a second
time. The initial head is included if black and M>0.
`watch s k M` compares the length with k. This is a finite
test given the board on those queries; equivalently, by
`Prefix.count`, the count depends only on the first M reads.
The source may have infinite support and arbitrary pose.

For a fixed realizable prefix of M reads let m be this count.
Among all sources realizing that prefix:

* m is the least possible size of the *entire* current black
  set queried at any nonnegative lag. `Prefix.visible` is the
  lower bound; `realization` and `crop_stock` furnish a finite
  source with just those m marks in the original pose.
* `sharp` characterizes equality: a competing source has at most
  m future-active marks iff its **whole** read tape equals the
  tape of the cropped source. At equality all future-active
  marks are already queried by the deadline (`tight_soon`).
  `Prefix.cropped` makes the canonical extension independent
  of the realizing source and its pose.

A single observed prefix does **not** force the actual future
in general. Extra unseen marks may be queried later. The sharp
conclusion concerns a minimizing extension, not equality of
total boards or absolute positions.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWindow` and its dependencies. Both modules are rebuilt
and all 36 theorem axiom reports compared exactly.
