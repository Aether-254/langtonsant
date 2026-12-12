# Seven east entries at a fresh cut; global 26-clock

For **any** finite path starting strictly west of X with the half-plane
x ≥ X initially white, reaching X+8 requires at least seven east entries
through X.  There is no bound on the height range, no western color
assumption, and no restriction on future behavior.  With x(N) ≥ X,
the same argument simultaneously at all intervening cuts yields

    2 (x(N) - x(0)) + 24 (x(N) - X) ≤ N + 89.

In particular 26 (x(N) - X) ≤ N + 87 holds at all times. Rotating this
estimate gives a finite-support L-infinity speed limit and, independently
of any bound on the strip width, a period bound

    26 max(|v₁|, |v₂|) ≤ P.

This is an upper bound on speed, not a positive speed or uniqueness theorem.

## Mechanism

* `FreshMachine`, `FreshCatalog`: encode a *passive piece* by eight bits
  per row in the local range [−10,9]. Passive pieces may occur in arbitrary
  even vertical translates. During a launch a larger frame stores just the
  active piece, not the entire board. On a first black read in a passive
  piece the checker considers merging it. New contacts increase the active
  cost, and the total cost never exceeds six. A pass checks all black contacts
  and all no-contact continuations; an out-of-frame read or timeout fails.
  A first attachment raising the active cost to at least five partitions
  the search by the new mask modulo five. All five shards are kernel-checked.
* `FreshStash`, `FreshFlight`: an actual path maintains an exact, disjoint
  decomposition into arbitrary translates. The passive component touched at
  the current site can be extracted, translated, and merged. The result
  `FreshPieces.launch` bounds the first six return excursions by relative
  x-maxima 0, 1, 2, 5, 7, 7. These bounds need not all be sharp.
* `FreshFees`: `FreshPieces.seven_entries`, `fresh_delay`, `fresh_rate`.
  The cuts from the endpoint back have fees 1, 2, 3, 4, 4, 4, 5, 5 and
  then 7. The proof counts actual eastward crossings, with one unit of slack
  for the horizontal phase.
* `FreshSpeed`: `FreshPieces.finite_bound`,
  `HighwayFrom.twenty_six_mul_linf`, `ConsistentWord.twenty_six_mul_linf`.

Run `bash check.sh` here with Lean 4.36.0 and Python 3. An optional absolute
path argument provides the release build containing `PeriodicWordRealization`
and `Symmetry`, instead of invoking Lake. The script recompiles five small
strip modules and this packet in a temporary directory. The optional search
program `make_pieces.py` regenerates the 46 catalog entries and the script
compares them byte-for-byte. This comparison is only a reproducibility
check: Lean proves the claims from the literals without trusting Python
or a compiled Boolean evaluator.
