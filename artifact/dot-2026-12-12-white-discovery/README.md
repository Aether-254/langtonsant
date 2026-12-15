# A uniform discovery bound

Import `SnowCheck`, namespace `LangtonsAnt.Oblique.Clock.Snow`.
All counts use the half-open time interval [0,n): the point at
time n has not yet been queried. Let V(n) denote the number of
distinct points read, and W(n) count only those that were **white
on the initial board**, before any updates. These are `Survey.reach`
and `Snow.white`, respectively.

1. **Any initial coloring**, finite or infinite:
   8W(n) ≤ 5n+17. The intercept 17 for this slope is exact, even on
   finite boards. Starting with one black mark at (0,1), first
   facing north at the origin, gives W(11)=9.
2. The same bound applies to W(T+n)−W(T) for arbitrary T. If B
   entries cover all initial black marks, then
   8(V(T+n)−V(T)) ≤ 5n+17+8B.
3. **Finite support**, without assuming any translation: there
   exists M such that for every T≥M and every n,
   8(V(T+n)−V(T)) ≤ 5n+17. No effective M is asserted.
4. Thus on a finite-support translating trajectory the discovery
   increment δ of `FreshVolume` satisfies 8δ ≤ 5P. This is a ceiling,
   not an assertion of optimality for translating ants.

## Certificate

The 55-row table keeps suffixes of the read history. Seven short
return patterns suffice. A return cue must end at its starting
position with no earlier return; it forces the next color and
cannot count as a discovery. Otherwise a white read costs at most
one discovery, and a black read cannot count as a new initially
white site. A nonnegative credit pays for short bursts. The kernel
checks each cue, each possible transition and the inequality
8·charge + credit(next) ≤ 5 + credit(current). The generating
heuristic is not part of the proof.

Run `bash check.sh` for manifest verification, the Lean 4.36.0
replay and the audit.
