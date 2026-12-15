# Exact ink-count interval and a witness for each entry

Import `LassoInventory`, namespace `LangtonsAnt.Oblique.Clock.Lasso`.
Fix read lists u,w and a radius R relative to the initial head.
Initial pose is unrestricted. The question is whether a board with
exactly N distinct black entries, all within the R-square, produces
u followed by infinite repetitions of nonempty w.

* `menu u w R` returns **none** if the stream is invalid, is not
  finitely realizable, or its mandatory ink does not fit the square.
  Otherwise it returns the two inclusive endpoints of the exact set
  of attainable counts. There are no missing integers between them
  (`menu_spec`, `interval`).
* `reserve u w R N` either fails, exactly when the count is
  impossible (`reserve_none`), or returns a concrete pose and a
  duplicate-free list of N marks realizing the **whole** tape
  (`reserve_stock`).
* `expand_iff` shows that any subset of the unvisited square sites
  can be added to the minimal seed, independently. Conversely,
  `upper` handles arbitrary poses by applying the inverse rigid
  motion to every mark.

These algorithms derive the spectrum by pointwise checks in the
square, not enumeration of colorings. Only the prescribed tape is
classified; there is no test for an unknown eventual period.
Run `bash check.sh` to verify the manifest, replay the Lean 4.36.0
sources and compare the audit and sample output.
