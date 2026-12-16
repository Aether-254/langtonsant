# Sharp first-visit gap at every displacement size

Import `BasinSpliceReport`, namespace
`LangtonsAnt.Basin.Splice`. All the models below have **infinite
initial support**. They do not witness finite-board attainment.

## Uniform family

For every integer m≥1, `family` provides an explicit model starting
at (0,0) facing east. Its drift is (m,2−m), of supremum norm m.
Physical translation starts at time zero. The primitive translating
period L is 2m+4 for m≥2 and 10 for m=1. The steady L-step increase
in distinct queried sites is 2m+2, attaining `Basin.Gap.gap` in the
nonballistic case. The two time parities each contribute m+1 at
**any** onset, measured relative to that onset.

* `Attains.motion_iff` describes every period and displacement,
  including a claimed translation only on a later suffix: they are
  exactly (kL,k·drift). `Attains.reads` gives the same divisibility
  criterion for read periods at every onset.
* `Attains.primitive` says that the eventual periods of the first-visit
  indicator are exactly the multiples of L. `Attains.range` gives all
  corresponding integral range gains. By contrast `static_clock`
  says that the raw position mark of Ripple has precisely the
  multiples of 2L as periods, starting at any chosen time.
* `window` counts an interval [n,n+L), excluding its final pose.
  The distinct-site gain equals 2m+2 exactly for n≥4 (m≥2) or
  n≥6 (m=1). The initially black **first** visits in that interval
  number m−1 at every start n when m≥2. For m=1 that number equals
  one exactly for n≥6. These are not counts of all black reads.

## Motion and initial exceptions

For m≥2 every mth column starting at x=0 has a six-move event.
It exits one row higher. Each other column has a black marker one
row below entry and exits one row lower in two moves. The preceding
column has cleared both sites required on the event's west edge.
The proof uses that edge condition at each induction step, not just
the appearance of a repeated finite trace. `signals` shows that the
stale phases are exactly 3 and 4 modulo L, except that the first
time 3 is fresh. The black discoveries occur precisely at odd phases
at least 6.

For m=1 the model is instead a ray y=x+2 starting at x=−2 and
two additional black sites (−2,−1), (−1,0). The frontier slides
one unit diagonally every ten moves. `Unit.signals` gives steady
discovery phases 0,1,4,9, plus discoveries at times 2,3,5; the
black subset consists of phase 4 plus times 3 and 5. The brief
prefix table is extended by a proved geometric nonoverlap bound.

## What the observations do not determine

`ambiguity` pairs the model with its reflected color complement.
At **every** time the discovery bit and Ripple's static position
mark agree between the two runs, but their read colors are opposite.
The displacement is reflected in x. Their initially black discovery
counts add up to total distinct discoveries at every prefix
(`exchange`); their respective L-step gains are C and 2m+2−C,
where C=m−1 for m≥2 and C=1 otherwise. The prefix exchange identity
also holds without a translation assumption. This comparison does
not assert identical pigment at matched sites.

## Replay

Lean 4.36.0. With `BasinGapReport`, `RippleComplement` and their
prerequisites already on LEAN_PATH, run `bash check.sh --direct`.
This checks the checksums, rebuilds all modules in a fresh directory
and audits the theorem axioms. Small finite tables are ordinary
kernel reductions; the unlimited trajectories are proved by induction.
