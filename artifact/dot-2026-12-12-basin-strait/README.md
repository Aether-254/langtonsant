# Strait: a conditional width-ten launch interpreter

Import `BasinStraitReport`, namespace `LangtonsAnt.Basin.Strait`.
Direct prerequisites: `BasinChannelReport` and `BasinInletReport`.
This packet proves **soundness only**. It includes no data trees,
does not assert a successful verification and does not establish
the classification unconditionally.

## What four tables would suffice for

`Closed q mode` requires a finite plan and a watch flag with both
initial membership and complete return closure checked by Lean.
`PairChecked q` requires `Closed q .vacant` and `Closed q .single`.

* `PairChecked.rebound` would imply `Reed.Rebound 10 12 q`
  on **arbitrary boards**. This is local in the following sense:
  the full trajectory has axial cap ten; a Reed trigger at X,y
  starts west of X with its eastern half-plane white, has the
  signed cut and parity restrictions, both low hits, at most
  one visit at (X−1,y+3) and the specified two-turn bounce. The
  conclusion is that no time reaches column X+12. These are not
  arbitrary cut locations without hypotheses.
* `classify` and `ten` specialize to **finite-support boards**.
  The two PairChecked hypotheses, one per sign, suffice for
  eventual standard motion iff some suffix has axial cap ten.
  This tests all pairs of queried sites on the same row or column,
  not arbitrary-position distances, and does not assert that all
  starts satisfy the cap. The four finite tests are sufficient,
  not asserted necessary.

## Distinguishing the western profiles

Normalize heights by writing (u,v) for the actual point
(X+u,sign q (y+v)), using sign false z=z and sign true z=−z.
The three Inlet layouts on row v=3 west of X are empty, {−1},
and {−3,−2} in relative columns. `.vacant` means that **the
adjacent point** (−1,3) is absent, not necessarily the entire
row. Both the empty and the two-point profile satisfy it, as
shown separately by `vacant_empty` and `vacant_remote`.
`.single` only needs the adjacent point present, using the
one-hit hypothesis of the trigger. `single_only` supplies that
case from Inlet. `remote_only` retains a stronger optional test:
the pair carries its own forced contacts, exact anchor and a
minimum western height of five instead of four.

The physical level in the checker is measured relative to
`Cone.base 9 q y` in **all** cases, even though the cap is ten.
It is v below and 9−v above, so level −1 is a possible upper
exit. The ordinary **signed offsets** v at entries and exits are:

| sign | profile | entry | exit |
| --- | --- | --- | --- |
| below | vacant | 4,6,8,10 | 5,7,9 |
| below | single | 4,6,8,10 | 3,5,7,9 |
| below | remote | 6,8,10 | 5,7,9 |
| above | vacant or single | 5,7,9 | 4,6,8,10 |
| above | remote | 5,7,9 | 6,8,10 |

Only single permits the special transition. Below, exiting at
v=3 forces reentry at v=4 exactly two moves later. Above, an
exceptional reentry at v=3 can only follow an exit at v=4 two
moves earlier; this cannot be the first entry. The exact spent
bit can change from false to true only on that unique pulse.
Ordinary western sojourns need not have any bounded duration.

## Ink, evidence and stop instructions

`Keep` retains both current eastern ink and accumulated occupied
positions for **every profile**. The initial ink is zero. Evidence
starts with the compulsory 2×2 low corner and only adds true
visits. Optional watch adds western entry/exit poses as well.
The spent bit and both masks must match on a table lookup.
Evidence does not mean the sites are currently black or were
already queried at the moment of that lookup.

The profile also supplies immutable evidence. Single adds the
four contacts on columns −1,0 at signed offsets 3,4. Remote adds
the four on −3,−2 at 3,4 and the high anchor (−1,15). These need
not fit inside the ordinary evidence sheet; their validity is
proved independently in `Frame.extra`. Vacant adds none.

Each program cell is 20 bits: nine for the stop selector and
eleven for the exact move count. Selectors 0–415 cite evidence
slots, 416 cites a static contact, and 417 tests black ink at
the exposed low corner, impossible since that corner is visited
only once and starts white. A geometric conflict needs distance
at least eleven on a shared row or column. Larger selectors
require an admissible first return with all successors present
(or an impossible exit), or leaving the allowed cut interval.
A walk leaving the stepping room is not by itself a proof of
failure; one of the terminal checks must still succeed.

Run `bash check.sh` here or `bash check.sh --direct` with Lean
4.36.0 and prerequisite oleans on LEAN_PATH. The script verifies
hashes, rebuilds the nine modules with warnings fatal, and audits
all theorem dependencies.
