# An exact translating-completion test with a radius and a black count

Import `BucketForecast`, namespace `LangtonsAnt.Oblique.Clock.Bucket`.
The observations are a list xs of read colors. The initial head
and heading are not supplied. Every completion must have exactly
N distinct initial black sites, all within max-norm radius R of its
own initial position.

* `judge R N T P xs` tests whether translation starts **at or before**
  T with the prescribed positive period P.
* `rangeJudge R N T K xs` tests the same property for some positive
  period ≤K, including the empty family K=0.

Neither requires the least period or a prescribed drift. The
verdict is a pair: first, whether a positive completion exists;
second, whether a negative completion exists. Thus (true,true)
means ambiguity and (false,false) means impossibility. The
theorems `judge_iff` and `rangeJudge_iff` cover every input prefix,
short or long. No translation or realizability promise is made.

## Method

After T+P reads a possible period fixes the full candidate lasso.
`approves` checks that the observed bits fit and that N belongs to
the fast interval from `LassoCensus`. With a positive completion
available, any other positive must have the same full tape
(after T+2K reads for a family). By `BucketPrefix`, a negative
completion exists exactly when some black and some white slots
remain free **and** the last local first visit of this positive
tape has not yet occurred. The last-visit test uses the fast
radius recurrence in `PortalGrowth`.

For shorter observations, split on missing bits only, pruning
impossible observations and, in the bounded family, cases where
all available periods have already failed. The search can be
exponential in the missing length. It does not enumerate initial
colorings or simulate a number of steps proportional to a large
requested R.

Run `bash check.sh` to verify the manifest, replay Lean 4.36.0 and
compare both the axiom reports and smoke examples.
