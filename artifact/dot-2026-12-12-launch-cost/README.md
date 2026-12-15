# The price of a first translating pose

Fix a positive physical launch T=t+1: this is the **least** time
from which any positive period translates the position and heading.
Assume a standard future, with U the first occurrence of the project's
fixed standard phase. Prices concern the **actual board** at T or
at t, not the original board at time 0. The radius is Chebyshev distance
from that instant's head. M and R below are *upper bounds* on black
count and radius.

At **every prescribed t ≥ 0**, the following sharp feasibility tests
hold. Theorems are in `LangtonsAnt.Onset.Cost`.

* `launch`: at T the feasible pairs are precisely
  **M ≥ 13, R ≥ 4, M+R ≥ 19**.
* `previous`: at t the corresponding test is
  **M ≥ 13, R ≥ 4, M+R ≥ 20**.
* `joint`: a simultaneous set of four bounds works iff it dominates
  one of the six bold rows below, coordinate by coordinate.
  `unique` shows each of those six corners forces its displayed gap.
* `classification`, `tight`: fixing the gap g=U−T requires **all four**
  bounds to dominate that row; a single finite start attains all four
  minima. No other g is possible. Necessity (`dominates`) needs no
  global finite-support hypothesis.

| g | count at t | radius at t | count at T | radius at T |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 15 | 6 | 14 | 5 |
| 7 | 15 | 6 | 14 | 6 |
| **23** | **14** | **6** | **13** | **6** |
| **24** | **13** | **7** | **14** | **6** |
| 25 | 14 | 7 | 15 | 7 |
| 26 | 16 | 6 | 15 | 7 |
| 27 | 15 | 6 | 16 | 6 |
| 28 | 16 | 5 | 17 | 6 |
| 29 | 18 | 5 | 17 | 5 |
| 30 | 17 | 4 | 18 | 5 |
| **33** | **16** | **4** | **17** | **4** |
| 34 | 17 | 5 | 18 | 4 |
| 35 | 19 | 5 | 18 | 5 |
| 36 | 19 | 6 | 18 | 5 |
| 37 | 19 | 6 | 18 | 6 |
| 44 | 18 | 5 | 19 | 4 |
| 55 | 20 | 7 | 19 | 7 |
| **96** | **16** | **5** | **15** | **4** |
| 97 | 16 | 5 | 15 | 5 |
| **101** | **15** | **5** | **14** | **5** |
| **102** | **14** | **6** | **15** | **5** |
| 103 | 15 | 6 | 16 | 6 |

This does not bound the initial ink needed to wait from time zero,
give a launch deadline for arbitrary finite boards, or prove every
orbit is eventually standard. Different prescribed times can require
different initial states.

## Proof

At t, the incoming edge forces the old position into the correct
place but the old direction must fail to repeat. The last-visit
theorem from `onset-pairs` implies this bit is never queried again.
Flip it and reverse the heading: the stream is now exactly standard
starting at guide index i=103−g. Crucially the resulting **board**
equals the actual board at time T, though the head is one step behind.

`LaunchMask` computes the exact live black subset by the same backwards
replacement idea as the immediate-phase `Fuse` masks; here the base
case is an independent direct check of the 16 live sites of the release
guide at its own canonical phase. `LaunchPose` transports every live
bit and both head centers by an isometry. `LaunchSeed` removes all
unused ink and proves that this preserves the exact onsets. Reversing
t steps supplies a finite start. `LaunchBill` checks each count and
each minimal radius under the kernel, then `LaunchFront` reduces the
22 options to the six incomparable corners.

## Replay

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with absolute paths to
the checked sibling `onset-pairs` modules and their release imports.
