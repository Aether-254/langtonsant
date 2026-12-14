# Exact circuits using finite local tests

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using an absolute
module search path including `FoldCircuit.olean` and its dependencies.
The script rebuilds the eight local modules in a fresh directory with
warnings as errors, then compares all axiom reports.

In `LangtonsAnt.FreshPieces.Fold`, the Boolean
`prospect F l r d q` tests a proposed one-column transition. Here
F is a positive budget **per preterminal launch**, not a cap on q.

1. The artificial preterminal launches for both lists must actually
   return within F steps each. Use the initial zero and then each
   listed height, as in the FIFO seed construction.
2. From the terminal source launch, inspect a finite segment of
   positive length q. It must stay in x ≥ 0 before q and arrive at
   x = 1 facing east at q.
3. The recorded heights at x = 1, including those from preparation
   and through this candidate arrival, must be exactly 0::r shifted
   by d, in order, with repetitions.

There is no test for a last arrival, physical prehistory, or equality
of infinite boards. `Film.restore` and `prospect_patch` prove that this
local test recovers the full translated half-plane board and every
deeper arrival ledger. `Patch.compose` composes both transfers.

`Prospects F n l r d q` chains n of these finite tests with total rise d
and duration q. An individual edge need not be permanent. A nonempty
**closed chain** is sufficient for a genuine translating seed and for
the original FIFO test at the same signature (`Prospects.to_test`).
Conversely, for v=(m,d) with m>0,

* `test_iff_prospects` equates the FIFO test at (v,P,l) with an m-edge
  circuit from l of rise d and duration P at any fixed fuel
  F ≥ max(1,P−2(m+1)).
* `test_iff_some_prospects` gives the corresponding equivalence with
  unrestricted existential fuel.
* `Panel.return_budget` bounds a returning launch duration by
  P−2(m+1) in a sufficiently far translating panel.
  `test_delay_budget` bounds a one-column terminal delay by P−2(m−1).

This is a local certificate characterization. No claim is made here
that every individual prospect is a physical edge or that every
finite-support trajectory eventually closes such a circuit.
