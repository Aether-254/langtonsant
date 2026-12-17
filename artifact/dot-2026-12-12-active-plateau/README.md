# A finite all-low block locks the future at first saturation

In `LangtonsAnt.Bilateral.Active.Plateau`, K denotes the first cap
whose universal optimal active-count rate is one. Active means
black at that time and queried now or later; this is **not** the
total black support, nor a locally observable cap test. The
threshold exists and is at most 22 by ActiveThreshold.

`criterion` identifies K independently: arbitrarily long contiguous
all-low blocks can occur at cap k exactly when K≤k. Below K,
`below` bounds their length uniformly over all source boards,
heads and intervals. At K, `first_model` supplies a single finite
normalized immediate translator all of whose times meet the cap.

**Uniform locking at exactly K.** `uniform` chooses N,L,H with
L<H and a finite list of at most 2^(N+1)−2 normalized examples.
Every example is finite, all its starting black sites are active,
it has positive period ≤N and all its lags meet cap K. Then for
any source and b:

* All H phases of [b,b+H) meet the cap if and only if **every**
  phase from b on meets it.
* In that case the actual source translates already from b+L,
  with positive period ≤N and nonzero drift. At that fixed delay
  the complete future read tape matches a listed example, and its
  entire pose path agrees after normalization north at the origin.
  This does not identify the full boards.
* `Menu.detect` bounds the actual earliest onset and primitive
  period. `Menu.appears` gives equivalence of any locking block
  with the appearance of a listed complete read tape.

The proof invokes stability at the strict jump to saturation.
The found maximizing phase has cap K throughout one whole
positive period, hence forever. Use the known block up to that
phase, and advance the translating suffix to delay L to recover
a representative from the same finite menu. The thresholds are
existential, not effective recognition bounds. The locking
assertion is not made for arbitrary caps above K.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveStability`, `ActiveThreshold` and their dependencies.
Both modules are rebuilt and all 16 theorem axiom reports compared exactly.
