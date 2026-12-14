# Sixteen escaping marks

For **every** initial state and every fixed finite list of excluded
sites, eventually **at every time** there are at least 16 distinct
black sites outside the list.  See `LowBlack.escaping_sixteen` in
`LowSixteen.lean`.  The cutoff depends on both inputs.  The marks need
not be the same sites from one time to the next.  The cover and cluster
versions are `outside_sixteen` and `Cluster.excess_sixteen`; the latter
gives `c.marks.length + 16 ≤ k` for a cofinal cluster of cap `k`.

The local result is `VirginCorner.eight_charge : Charge 6 8`.
If the ant begins and ends strictly west of a white half-plane and
penetrates to its seventh column or farther, at least eight marks
remain on the final seven columns up to the maximum reached.  The
board west of the white half-plane is arbitrary.  No singleton
classification, eventual highway hypothesis or recurrence assumption
is used.  This is a lower bound, not a sharpness or divergence claim.

## Proof

* Write `X` for the maximum x-coordinate reached. The previous fresh
  three-column theorem leaves at least six marks in `[X−2,X]`.
  An additional occupied column in `[X−6,X−3]` costs at least two,
  so assume those four columns are restored. The signed residue of
  each remaining column is zero modulo four, hence the total is even.
  A counterexample would therefore have at most six marks in the band.
* For such a counterexample let `L,U` be the minimum and maximum heights
  of the surviving marks in the band. The northeast and southeast
  trace-hull witnesses show that **every** visit in the band lies
  between those heights. This step only needs a finite run.
* A west-entry 7×6 certificate rules out `U−L ≤ 5`: no surviving mark
  is then possible at `X`. The top four and bottom three rows are thus
  disjoint.
* The upper 4×4 test from `excess-fourteen` costs at least three,
  except for two same-sign marks on `X−2`. The latter force four on
  that column in addition to four on `X−1,X`. The lower-right test
  costs four on the bottom three rows. Use seven or six columns so the
  translated axis parity is zero; both crops contain the final three
  columns and have a restored gap to the west.
* The disjoint charges give at least seven, contradicting at most six.
  The existing `Charge.escape` and `Charge.excess` conversion doubles
  the charge via opposite far half-planes.

## Replay

Run `bash check.sh` from this directory in the release tree with Lean
4.36.0 and Lake on PATH. The script builds the prerequisites and
strictly checks the packet, then compares the 26 axiom reports.
`FrontierGateSound.lean` checks the byte-coded local transitions against
the original move and turn for each cell, color and direction. The
finite closure witnesses have 77 and 48 masks for the two short-box
parities, 3,470 for the width-six lower cap and 18,066 for width seven.
They are stored as binary trees of offset bitsets. Each leaf is
checked for **every** indicated mask against all compatible entrances,
and for the claimed terminal property. An exit through a forbidden
wall can be ignored only under the path bounds in the soundness lemma.
The generation code is optional and not in the trusted base. To
regenerate the data and check shards in an empty directory, use
`python3 generate.py OUTPUT_DIRECTORY`.
