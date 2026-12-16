# Joint budgets at both ends of a standard overlap

This extends the left-endpoint budget in `bilateral-pairs` and
`bilateral-catalogue`. It is about opposite views of the same n+1
reads, not the two adjacent snapshots in a one-sided launch.

Fix 0 ≤ i,j < 104. At time zero the current state s has phase i and
`reverseC s` has phase j. At time n the second state whose ink is
budgeted here is **reverseC (run s n)**, not the ordinary snapshot.
Reversal flips the head bit. The phases at this far state and its
own reversal are (j+104−n) mod 104 and (i+n) mod 104.

In `LangtonsAnt.Bilateral`, `two_ends` proves that the same finite
witness meets both caps (m,r) and (M,R) iff:

* `Safe i j`, n ≤ 27 and `Streak i j n`;
* the left joint list fits m black sites and centered Chebyshev
  radius r;
* the far joint list at the displayed far phases fits M sites and
  centered radius R.

These are simultaneous upper budgets, not exact-count requests.
`any_ends` quantifies out i,j in a finite phase test. No new roster
or numerical table is needed. The key is that the joint seed has
no black marks outside the two-sided query set. This property is
preserved when changing viewpoint and reversing; `reflected_seed`
identifies the entire far seed up to a quarter-turn and translation.
Arbitrary extra ink off the orbit does not have to be symmetric.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`BilateralStreak` and its dependencies. Both local modules are
rebuilt and all 23 theorem axiom reports compared exactly.
