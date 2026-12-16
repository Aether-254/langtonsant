# Changes of the last-contact deadline

Import `SignTraceDelta`, namespace `LangtonsAnt.SignTrace.Delta`.
Use Lean 4.36.0. Run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceShifts` and its dependencies. Seven local modules
are rebuilt in a fresh directory and the axiom audit compared. Verify
files with `sha256sum -c SHA256SUMS.txt`.

## Local law, not assuming translation

All times here are **absolute query indices**, before turning or flipping.
At t reset the reference to the full coloring then present. Look for
indices i≥t where the site queried at i was black at t (not necessarily
black when read at i). If there are no such queries set D=t. If there
is a last one, set D to its index plus one. Otherwise no finite deadline
exists. `EndAt s t D` packages the first two cases without assuming one.

Suppose the deadlines at t and t+1 are D and E. Only the site queried
at t changes its reference bit. This gives exact local consequences:

* D<E iff the present site is queried at some index ≥D. The read at
  t is **white**, and the final query of this site is exactly E−1.
* E<D iff the present site is queried at some index ≥E. The read at
  t is **black**, and the final query is exactly D−1.
* D=E iff no query of that site occurs at or beyond min(D,E). No
  inference of a turn from an arbitrary flat transition is used.

See `rise`, `drop`, `up_iff`, `down_iff`, `flat_iff`. In a strict change
max(D,E)−(t+1) is a multiple of four by the same-site clock. The
zero case is possible only for D=t, E=t+1, with last query t itself.
Otherwise the last query is at least t+4. At the endpoint D=t+1 the
next deadline must be E=t+1, with a black read and last visit t.
There is no claim that the whole tape is invertible from these data.

## Existence versus recurrence

For a finite initial board a finite deadline exists at t **iff**
every recurrent site is white in the snapshot at t (`snapshot`).
A finite deadline at every shift, equivalently every sufficiently
late shift, holds **iff** no site recurs infinitely often (`eventual`,
`finite_iff`, `nonrecurrent`). This characterizes pointwise transience,
not a proof of transience for all finite ants. On arbitrary boards
`all_iff` additionally requires finite initial active support, i.e. only
finitely many initially black sites are ever queried. No uniform bound
on D−t is assumed or deduced from pointwise finiteness.

## On a certified translating orbit

`align` identifies the deadlines for every shift, including transients,
as D(t)=t+L(t) from the finite reset atlas. On the translating suffix,
L(t)≥2 and D(t+p)=D(t)+p. For a strict absolute rise the next L is
divisible by four and at least four. For a strict absolute drop the
current L is 1 mod 4 and at least five. In every p consecutive transitions
of the translating suffix some D jumps by at least two, and some **relative**
delay decreases (`jump`, `fall`). The latter can be an absolute plateau;
no absolute drop in every translating cycle is claimed.
