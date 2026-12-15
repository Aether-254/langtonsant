# Strictly below 11% local time

For any board, site p, starting time T and window of n queries,
let V count the times in [T,T+n) at which the head is at p.
The terminal pose is not a query in the window. The choice of
board, start and point is entirely unrestricted.

`LangtonsAnt.RangePower.Root.Shift.windows` gives

    396831936 V ≤ 43651509 n + 1353196779.

The coefficient 43651509/396831936 is **strictly** below 11/100.
This yields 100 V < 11 n whenever n ≥ 341716355 (`point`), plus a
uniform linear margin for n ≥ 684871528 (`uniform`).

If instead 11 k ≤ 100 V(k) holds at every prefix k ≤ n of a
single window, then n ≤ 36075627 and V(n) ≤ 3968319.
Equivalently there is always a prefix 1 ≤ k ≤ 36075628 with
100 V(k) < 11 k. This concerns the **weak** threshold, including
ties. These new cutoffs are not claimed sharp. The earlier exact
136 deadline for sustaining a *strict* inequality, and the optimal
additive constant at slope 11/100, are unchanged.

## Argument

1. The previous estimate is 100 V ≤ 11 n + 305. An interval where
   every block of 31 queries hits p has V ≤ A = 3968319.
2. To see the cap, drop the first and last 16 queries, costing at
   most eight hits. Every remaining query is within 14 steps of p:
   an apparent distance of 15 can be ruled out by shifting the
   block by one, since returns at gaps 30 or 31 are impossible.
   Both coordinates therefore stay below the corresponding
   coordinate of p plus seven.
3. Face the upper-right corner after trimming the first and last
   visits. Each backward port costs one unit plus one copy of a
   forward continuation and two of a transverse one. Swapping the
   axes upon each transverse move gives the recursion in
   `ShiftWall`. For the two initial arms the cap is 992077 each,
   hence at the root 4·992077 + 3 = 3968311 before the end losses.
   This is a short kernel-checked arithmetic evaluation; no new
   board or trajectory search is involved.
4. Multiply the previous affine estimate by A. In a window with
   no empty block the extra 36 V costs at most 36 A. Otherwise
   split at an empty 31-block and apply induction to each side:
   the missing block pays exactly the second offset 341 A.
   This yields (100 A + 36) V ≤ 11 A n + 341 A. The weak prefix
   bound follows because a gap of length 31 would itself exceed
   the available 305 units of credit.

## Replay

Use Lean 4.36.0 with compiled `RootNine`, `ConeQuarter` and their
dependencies in an absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Six modules rebuild with warnings fatal. The audit compares all
24 public declarations with their supplied axiom reports.
