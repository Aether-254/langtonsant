# Running the compressed graph and recovering the full ordered roster

Entry point `import RunStream`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run`.
Use `bash check.sh PATH` with **SpindleUnique** and dependencies.
This is a symbolic verification of executable functions. No instance
of the exponential graph search is run.

Let m=shrink l, C=Bright.card m, p=half |m| and L=2p. Put H=C when
|m| is even and H=floor(C/2) otherwise.

* `chase` follows the deterministic partial graph for at most the given
  fuel, stopping on an undefined edge or the first positive hit of the
  target. `chase_iff` proves the result by comparison with finite walks.
* `graph m z` checks the cheap guards, searches through H steps from z
  back to z, and validates the separate mass and literal-mask test
  `seen` only at the first return. `graph_iff` proves exact equivalence
  to `Spindle.Accept` on m=shrink l, not on every repeated spelling.
  A late return beyond H need not be impossible, but cannot be accepted.
* `stream l` uses tail-recursive outer and inner loops without first
  materializing the full range of C vertex indices. `stream_eq` proves
  it returns the same first accepted pair as `solve` in increasing vertex
  order. `stream_iff` decides global occurrence. `stream_valid` followed
  by `Accept.sound` gives a physical, literal-phase witness. Its vertex
  z is compressed; use `ticket m z` for the actual seed.
* `rows`, `reads` and `periods` compute the accepted pairs, exact ordered
  primitive read roots and least physical periods. `rows_iff`, `reads_iff`
  and `periods_iff` are bidirectional. There are no repeated accepted keys
  and no duplicate read words, without a final deduplication pass
  (`keys_nodup`, `reads_nodup`). Periods can repeat; `spectrum` says the
  period list is exactly the read-word length list, including repetitions
  and order. At most C words are returned.

Each successor uses local physical checks through M+L as in Track.
Each terminal label check on a k-step circuit uses records and mass
on [P,2P) with P=Lk, through state time 2P inclusive. Words are extracted
by cyclic rephasing of the first P reads. These horizons concern a
single tested seed or edge. The code does not cache edges globally and
no practical running-time bound is claimed.
