# Exact ordered read roots at a prescribed record phase

Entry point `import RosterNames`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
Use `bash check.sh PATH` with **RosterDecide** and dependencies.
No concrete enumeration is attempted.

## What is counted

`Joint l w` says that l is a nonempty record mask, w is a nonempty
**primitive** read word, and there exist a legitimate view and one
departure T from which both literal words repeat. Thus the query
color at departure T+i is w[i mod |w|] and the record bit at that
same departure is l[i mod |l|]. Neither phase is quotiented out.

`names l` enumerates exactly these ordered w (`names_iff`).
`recognizes l w` tests membership. The same test characterizes
`LateJoint`, which permits any finite initial discrepancy in the read
word while still indexing it relative to T: advancing the common
origin by a sufficiently large multiple of **both** lengths gives an
exact pair. This is an existential equivalence, not a backward claim
that all earlier reads agreed at the original T.

The list has at most N entries (the compressed mask's transcript bound).
Its list of lengths is exactly `roster l` including order and possible
repetitions. Each length is the true least eventual physical period,
not merely a possible translating period. No uniqueness of seed
indices is asserted.

## Why one phase per retained pair suffices

Use m=shrink l, primitive with exactly the same ordered infinite bits.
Let its stride be L=2p, selected marked offset d and count a. A source
realizing the pair has true least physical period P=|w|=Lk with 1≤k≤N
by the individual-source bound. Rotate the trajectory so the chosen
record faces east; rotations preserve the complete read word.

At any chosen post U=T+d+1+L(p+i) we can crop a transcript seed. The
period guarantees a positive name collision at k. The finite-return
and post-return tests hold for its first match, and the least physical
period on the source is unchanged on the copy. Thus that first match
must itself be k (`post_accept`).

The new seed's stamp is E=P+(L−d−1). Choose i<k with k dividing p+i+1.
Then U+E=T+L(p+i+1+k) is exactly T modulo P. Hence the read word from
E is **w itself**, without any leftover cyclic rotation. Conversely every
retained pair realizes its computed word and the requested mask from
its own stamp. The executable takes the already certified first P reads
and cyclically shifts by E (`word_short`), so computing the ordered
root does not require simulating the whole additional block at E.
