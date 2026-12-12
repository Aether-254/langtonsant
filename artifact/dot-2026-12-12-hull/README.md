# Endpoint geometry and completed-cut separation

Run `bash check.sh` here with Lean 4.36.0. Only the indicated small
sibling sources and their release dependencies are used.

## Endpoint geometry (LangtonsAnt.TraceHull)

For every initial board and every finite segment, mark the two endpoint
head positions and the cells whose colors differ between its endpoints.
Then:

* Every observed position has a marked position weakly northeast of it.
  This holds in each of the four orthants (`orthant`).
* Every integral half-plane a x + b y ≤ C contains the entire segment
  **iff** it contains all marked positions (`half_plane_iff`).
* If the head starts and ends west of X but reaches X or farther, a cell
  in the furthest reached column still differs from its initial color
  (`record_mark`). Whiteness is not needed.

Proof: choose a northeast-maximal site among those dominating the given
point. Unless it is an endpoint, every observed visit has an incoming and
outgoing neighbor in the trace. Neither neighbor can be north or east
of it. The fixed arrival axis therefore forces one and the same corner
color. Colors alternate at successive visits, so the site was visited
exactly once and is marked. Rotate for the other orthants.

## Passage histories (LangtonsAnt.FinitePassage)

For X < Y with initially matching east half-planes in their recentered
frames, a nonempty completed history at Y cannot occur at X at the same
or any later horizon (`completed_key_separation`). If the X history is
still pending, the matched history forces it to complete by replay. Its
maximum x must then be at least as large as the old Y-side record. But
agreement of the initial and terminal framed half-planes would transfer
a changed extremal cell to a site Y−X farther east on the old trace,
where the board is untouched.

In particular, `reached_passage_shift` strengthens the finite translation
test: it suffices that the larger fresh cut was reached **sometime** by
the horizon, not that the head is still east of it. Equal normalized
histories force that latter fact. Thus `DistinctThrough.reached` gives
simultaneous injectivity on all previously reached fresh cuts before a
trigger, including cuts the head has retreated behind. Empty histories
on unreached cuts are not counted.
