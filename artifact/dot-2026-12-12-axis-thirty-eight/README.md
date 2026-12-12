# The 38-clock from two nearby cuts

Start west of X with the eastern half-plane initially white. Write E(U)
for the number of east entries into column U by time N. Then

    x(N) ≥ X+11  ⇒  E(X) ≥ 10  or  2 E(X) + E(X+2) + E(X+3) ≥ 40.

A missing entry below ten requires two units of surplus across the next
two charged cuts. Each surplus entry is reachable from at most two cuts.
Concretely, write S(U) = max(0, E(U) − 10) on cuts no farther than x(N),
and zero past it. The balance 2 S(X) + 2 S(X+1) + S(X+2) shifts by
S(X+2) + S(X+3) − 2 S(X) when X advances. Summing the finite bound,
including the eleven-cut endpoint correction, gives

    2 (x(N) − x(0)) + 36 (x(N) − X) ≤ N + 209    if x(N) ≥ X,
    38 (x(N) − X) ≤ N + 207                       for all N.

After rotation this holds with a support-dependent constant for the
L-infinity norm on every finite-support trajectory. Every translating
tail has P ≥ 38 max(|v₁|, |v₂|), and P ≥ 76 for positive P by axis parity
and the unit-diagonal exclusion. The same bounds hold for consistent
read words. The argument assumes neither a transverse strip nor that the
motion outside the eastern half-plane is periodic.

The driver optionally keeps precompiled products in a second argument.

## Why charges survive separate launches

A passive piece stores an eastern black mask, a launch count and a lower
bound on the total crossings it has earned into X+2 and X+3. A new launch
starts with no active ink and no income. At a first contact with a passive
piece, it takes the mask together with its launch count and income. That
piece leaves the passive partition. Each new eligible eastward step adds
one unit to the active income. A west return can create a new piece only
if its claimed income does not exceed the active income. The total stored
plus active income therefore never exceeds the actual crossing count.

The 1,547 passive cards have costs one through eight. The 67 shards cover
all possible first mergers into cost at least five; their bucket index
depends on both the active and passive bitmaps. Subsequent mergers only
need the ten cards of costs one through four. At cost nine a deterministic
replay can stop once the income reaches 22 or the ant returns west.

The driver optionally keeps precompiled products in a second argument.

## Verification

Run `bash check.sh` here with Lean 4.36.0 and Python 3. Alternatively
pass an absolute directory of prebuilt release modules. The script uses
a temporary directory, one Lean thread, and a 2,200 MB memory limit.
The 67 kernel reductions took about five minutes on the original host.
Only `EightMachine` and `EightStore` are needed from the 34-clock;
the earlier search is not repeated. No behavior of the Python generator
is assumed by the proofs. Its tables and all its shards are checked.

* `make_nine.py`, `NineMachine`, `NineCertificate`: produce and check
  the pool and launch tree by kernel reduction.
* `NineStore`, `NineContacts`, `NineSolid`, `NineFlight`: the disjoint
  board partition, contact completeness, deterministic replay and
  conservation of income under a bounded-cost launch.
* `NineTransfer`: `FreshPieces.Nine.transfer` as above, the weaker
  `ten_transfer` disjunction, and `fresh_delay` and `fresh_rate`.
* `NineSpeed`, `NinePeriod`: `FreshPieces.Nine.finite_bound`,
  `HighwayFrom.thirty_eight_mul_linf`, `ConsistentWord.thirty_eight_mul_linf`,
  `HighwayFrom.seventy_six_le_period`, `ConsistentWord.seventy_six_le_period`.
