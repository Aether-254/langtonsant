# One finite lookahead for an entire profile, simultaneously for all caps

At a snapshot, an active mark is black now and queried at a
nonnegative lag. A visible mark is black now and queried before
a prescribed finite deadline. In both cases count sites, not
visits. The source may have infinite support and arbitrary pose.

In `LangtonsAnt.Bilateral.Active.Deadline`, `common` and
`finite_shadow` give the following uniform statement. Fix only
the window length H. Choose M≥H, **before** the source and
before any cap or sample. For every source s there is one crop
time H≤t≤M such that:

* Keep exactly the sites black in s queried at lags **strictly
  below t**. This finite starting board has ≤3H marks, all used.
  It has the original pose, the same first H reads and therefore
  the same H+1 poses from time zero through H.
* For each j<H, the number of future-active marks of this same
  cropped trajectory at lag j is no larger than the number of
  sites black in the original trajectory at lag j and queried
  at some time in [j,M). Colors are those at lag j, not time 0.
* In particular a cap confirmed by looking at M queries **from**
  lag j transfers, since that is at least the remaining M−j.
  `Common.transfer` rebases an arbitrary interval [b,b+H) and
  transfers all such sampled times and all caps to a single
  finite representative. The zero-length case permits M=t=0.

If more than 3H sites are initially visible, at most j of them
can be charged to the first j queries. The H-crop then suffices:
its true cost at j is ≤H+j. Otherwise first crop at M to get
a finite-cap normalized source. A finite branching argument
charges every early disagreement to a fresh active site.
Each leaf has a common local deadline N for seeing its active
stock at every j<H. When all H+N reads match, ActiveVisible's
equality case transfers the **whole** leaf tape to the crop at
t=H+N. The bound M is chosen over all branches in advance.

Only one-sided cost domination is proved. The representative is
not claimed to follow the actual path forever. The deadline is
existential, not a computable cutoff or a claim of sharpness.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveVisible`, `ActiveGrowth` and their dependencies. Both modules
are rebuilt and all 21 theorem axiom reports compared exactly.
