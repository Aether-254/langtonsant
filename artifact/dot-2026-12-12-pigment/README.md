# An eventually exact flag from black coordinates alone

Import `PigmentVerified`, namespace `LangtonsAnt.Pigment.Verified`.
`Pigment.flag` reads only the current list of black coordinates.
It does not read the head location, heading, starting board, or
elapsed time. On every finite-support orbit there is a time after
which the Boolean equals the truth of eventual standard translation.
The claim holds for every exact listing of each snapshot, with
arbitrary order and duplicate entries.

* `positive`: a true flag certifies the given start only if the
  listed board is actually a later board of that orbit and its black
  extent is at least twice the starting radius. The latter includes
  the initial ant head as well as the initial black cells. The
  displayed extent does not include the current head.
* `witness`: for a finite-support start, eventual standardness holds
  exactly when there is a reachable black snapshot with the required
  size that passes.
* `shared`: if two finite-support orbits have exactly equal boards
  at arbitrarily late observations in both orbits, either both are
  eventually standard or neither is. Their heads and observation
  times need not agree. This is not a statement about a single
  coincident board.
* `reduction`: the original conjecture is equivalent to eventual
  all-true output of the flag along every finite-support orbit.
  There is no known bound on the settling time in this test, and
  an isolated false flag is not a negative finite-time certificate.

Run `bash check.sh "$prior_olean_paths"` with Lean 4.36.0 and
compiled PaletteVerified, BoardTraceDensity, BoardTraceDecode,
WidthTenConjecture and DiagonalStripVisits and their dependencies
on the absolute search path. No new numerical certificate is used.
