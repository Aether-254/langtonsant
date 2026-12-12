# The 30-clock and the 60-step minimum period

For any finite trajectory starting west of X with the eastern half-plane
initially white, let E(U) count all east entries through column U by time N.
Then

    x(N) ≥ X+11  ⇒  E(X) ≥ 8  or  E(X+8) ≥ 9.

The earlier packet gives E(X) ≥ 7 in this case. Thus a missing eighth
entry can be paid by a distinct ninth entry eight columns ahead. Summing
over all fresh cuts (including the endpoint corrections) gives

    2 (x(N) − x(0)) + 28 (x(N) − X) ≤ N + 129    if x(N) ≥ X,
    30 (x(N) − X) ≤ N + 127                       for all N.

For arbitrary finite initial support, a bound with coefficient 30 on the
L-infinity norm follows by rotation. In particular every translating tail
has P ≥ 30 max(|v₁|, |v₂|). Unit-diagonal exclusion and axis parity now give
P ≥ 60 whenever P is positive. All period bounds apply equally to consistent
read words; the P=104 case does not follow from this bound alone.

## Verification

Run `bash check.sh` in this directory with Lean 4.36.0 and Python 3.
Alternatively pass the absolute release build directory as its argument.
The script rebuilds five small strip modules and the needed fast-axis
modules in a temporary directory, then checks these eight modules with
one Lean thread. The largest module is `SevenCertificate` (about two
minutes in the original environment). `make_seven.py` reproduces the
literal lists; the kernel does not rely on its correctness.

* `SevenMachine`, `SevenCertificate`, `SevenContacts`: continue the
  unbounded-transverse argument through cost seven. There are 175 normalized
  cost-six passive pieces. All 19 shards use kernel reduction, with only
  the residue of the first merge costing at least five varied.
* `SevenBridge`, `SevenFlight`: the thirteen first-arrival pairs at X+8
  surviving the previous test are checked individually. All passive pieces
  have then been consumed, so ordinary deterministic replay suffices. Before
  reaching X+11 a west return or an additional eight east entries at X+8
  are forced.
* `SevenTransfer`: theorems `FreshPieces.Seven.transfer`, `fresh_delay`,
  `fresh_rate`. The transfer is applied through an eight-column running
  balance so no ninth entry is charged twice.
* `SevenSpeed`, `SevenPeriod`: `FreshPieces.Seven.finite_bound`,
  `HighwayFrom.thirty_mul_linf`, `ConsistentWord.thirty_mul_linf`,
  `HighwayFrom.sixty_le_period`, `ConsistentWord.sixty_le_period`.

These are necessary conditions and finite-prefix estimates, not a proof
that all orbits have positive speed or a translating tail.
