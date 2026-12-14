# Eighteen-mark excess for a standard reverse comparison

For a cofinal cap-`k` cluster `c` of a finite seed, assume that the
**persistent core in reverse pose**, `back c.core`, is eventually
standard. Then `c.marks.length + 18 ≤ k` (`Cluster.standard_eighteen`).
The initial ant need not be standard. Its reverse core is a different
initial state; the hypothesis is not known in general.

In particular a cap-17 cluster would have to be a singleton with
a nonstandard reversed orbit (`Cluster.seventeen_obstruction`).
The pointwise conclusion
`eventual_eighteen_of_single (s : State) :`
`(∀ p d q, EventuallyStandard (one p d q)) → Floor s 18`
takes the full singleton statement **as a premise**. This lightweight
replay does not import the 2,215 early-cell certificates and is not
by itself an unconditional floor of 18 or an escape/divergence result.

## Geometry

1. In standard coordinates, a late reverse comparison reaches a
   southwest contact. Its distance from both central axes is large.
   The same terminal snapshot in the forward direction has at most
   17 black marks outside a large central square, if the claimed
   excess fails. There is also a far witness in each closed quadrant
   about the fixed pose. A witness need not be far on both axes.
2. The wide-notch obstruction from the seventeen-mark packet already
   rules out far positive witnesses on both axes. If the positive
   vertical witness is missing, the two upper quadrant witnesses
   instead supply remote east and west flanks. Each flank lies within
   seven columns by the two opposite eight-mark charges and stripe
   pairing.
3. Four marks survive in the upper seven rows of **each** flank.
   Half-turn and quarter-turn coordinates put both problems into a
   southeast cone; there is an extra six-line restored margin on the
   appropriate side. If only three marks survived, repeat marks to
   form a triple including the tip. Some translated 4×5 or 7×3 crop
   would then contradict a checked terminal-mask invariant. The wall
   exclusion is local, using the trace hull at both endpoints of the
   finite run, not an infinite strip hypothesis.
4. The two disjoint flanks give a reservoir of eight exterior marks
   above the conservative level `−R−86`. When a far positive witness
   exists its ordinary eight-mark charge suffices instead. Compare
   the reservoir with the bottom seven (respectively three) rows and
   any disjoint additional paired rows. Below the level, all occupied
   rows lie among the first three and one possible spare of the next
   four. Rotate for columns. This is exactly the product location
   ruled out at a southwest contact.

## Verification

Use Lean 4.36.0 and run `bash check.sh`. The sequential script builds
the needed release roots, replays the dependencies including the
wide-notch checker, and compares the axiom output. All finite
calculations are checked by Lean. `python3 generate.py OUTPUT_DIRECTORY`
regenerates nine data/proof modules in an empty directory. The generator
only suggests a 14,110-mask cover and one candidate crop for each of
2 orientations × 2 parities × 7 tip positions × 49² ordered other
pairs; coverage and every rejection are independently established
in Lean. The 7×3 cover is shared with the sixteen-mark packet.
