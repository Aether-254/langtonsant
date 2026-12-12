# The 34-clock and the 68-step minimum period

Start west of X with the eastern half-plane initially white. Write E(U)
for the number of east entries into column U by time N. The new finite
cut estimate is

    x(N) ≥ X+13  ⇒  E(X) ≥ 9  or  E(X) + E(X+9) ≥ 18.

Every missing entry below nine can be paid from a distinct surplus entry
at the cut nine columns ahead. Telescoping over the fresh cuts, including
the endpoint correction, gives

    2 (x(N) − x(0)) + 32 (x(N) − X) ≤ N + 185    if x(N) ≥ X,
    34 (x(N) − X) ≤ N + 183                       for all N.

Rotation gives an L-infinity speed bound with coefficient 34 for arbitrary
finite initial support. Hence every translating tail has
P ≥ 34 max(|v₁|, |v₂|). Axis parity and the unit-diagonal exclusion imply
P ≥ 68 for a positive period. Both inequalities hold for consistent read
words as well. They are necessary conditions, not a claim that all
trajectories eventually translate.

## Verification

Run `bash check.sh` here with Lean 4.36.0 and Python 3. Alternatively
pass the absolute release build directory to that script. It rebuilds
five strip modules and five fast-axis modules in a temporary directory
and checks the new modules with one Lean thread. The 31 kernel reductions
took about five minutes in the original environment.

* `EightMachine`, generated `EightChecks0` through `EightChecks7`, and
  `EightCertificate`: a kernel-verified launch search. The active board
  records both black cells and all cells already read, so a later passive
  attachment cannot change any of those reads. The 513 candidate passive
  pieces have costs 1 to 7; their vertical translates are not bounded.
  On the first merge taking the cost to five or more, the search selects
  a residue modulo 31. All residues are checked. `make_eight.py`
  regenerates the pool and shards but is not trusted by the proof.
* `EightStore`, `EightContacts`: the board invariant, sparse contact tests,
  and closure under choosing a piece at an occupied site.
* `EightSolid`, `EightFlight`: at cost eight the remaining board is wholly
  active. A packed deterministic replay checks for a west exit or enough
  entries into column nine. Before the last attachment, each return must
  also restore a valid partition if there is a launch left to check.
* `EightTransfer`: `FreshPieces.Eight.transfer` as above, the weaker
  `ninth_transfer` disjunction, and `fresh_delay` and `fresh_rate` using
  a nine-column running balance.
* `EightSpeed`, `EightPeriod`: `FreshPieces.Eight.finite_bound`,
  `HighwayFrom.thirty_four_mul_linf`, `ConsistentWord.thirty_four_mul_linf`,
  `HighwayFrom.sixty_eight_le_period`, `ConsistentWord.sixty_eight_le_period`.
