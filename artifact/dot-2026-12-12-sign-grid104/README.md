# A one-way 104-step reformulation

Import `SignGrid104`, namespace `LangtonsAnt.SignTrace.Grid.Classified`.
Use Lean 4.36.0 and run `bash check.sh "$LEAN_PATH"` with absolute
compiled paths for `SignTraceGrid`, `Period104Verified` and dependencies.
Verify files with `sha256sum -c SHA256SUMS.txt`.

On each finite-support board, eventual standard translation is
equivalent to each of the following eventual conditions:

* Any pair of equal query sites stays equal after shifting both
  times by 104 (`forward`). No converse is imposed.
* The corresponding one-way condition on adjacent scalar reset
  comparisons holds (`comparisons`).
* All reset Hamming distances repeat when both endpoints move
  forward 104 steps (`metric`).

Thus each nonstandard finite-support orbit must have arbitrarily
late i<j with coincident query sites but different sites 104 steps
later (`not_standard`). There is no bound on j−i in this statement.
`conjecture` is an equivalence, not a universal proof.

The period-to-standard direction invokes the already checked
`Period104Certified.standard_of_translation`. Its span premise is
discharged by `Period104Certified.checked_span` via
`RankPorts.layerWidth_le_thirteen` for consistent period-104 words
of normalized drift (2,−2). No width assumption is made on the input.
The relevant published period-classified sources have SHA-256:

```
41581be3fad794a5e83e235b34c219a356fe83bac726c47e23c83d83ef3467fd  Period104Verified.lean
a8c8692c80c7389579c3cc0e3996ee26d81ddc672b417daf9cb1acf8210d82f2  Period104Bridge.lean
4b2e70ecca9f55526c7b71f4619dcd1ac224ee63689ce2a6d8809646833d4312  RankedSpan.lean
```
