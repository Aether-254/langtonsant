# Timed marks on one axis force a translating tail

Entry point: `import BeamForever`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam`. Run `bash check.sh PATH` with
`TipCode.olean` and its dependencies on the supplied Lean search path.
No generated instances or numerical horizon checks are used.

Let `q > 0`, `D = floor((q−1)/2)`, `N = 2^(2qD)`.
For a view with a legitimate fixed initial enclosure (including the head
and ink), a mark at departure time n means the next move grows the running
historical rectangle. Sample one phase: require a mark at t+2q·i for
i=0,...,q+N+D inclusive. Other marks are allowed at *every* intervening
tick. No bound on either initial dimension or any transverse travel is
required.

* `spokes_iff`: the finite requirement is equivalent to marks at that same
  progression forever. It makes **no** negative prediction at other phases.
* `Spokes.force`: there are i,k with k>0 and i+k≤N and a vector w with
  max(|w.x|,|w.y|)≥k. From state time t+2q(q+i)+1 the original ant's poses
  translate by w every 2qk updates and its queried colors repeat. The
  period need not be primitive. `Spokes.collision` accepts any collision of
  the length-2qD read names at two of the N+1 candidate posts.

Why the one-sided reduction works:

1. Sampling at even gaps fixes the advancing axis. Its historical span
   has grown by at least q before sample q. At most q moves in this axis
   are possible until the next sample; visiting the opposite new exterior
   site would require traversing the old width plus two. Thus the sampled
   side is locked. Rotate to east.
2. The ant lands facing east on a blank half-plane including the landing
   column. Consecutive posts advance by at least one. In q horizontal
   moves with positive net displacement the horizontal retreat is at most D.
   Hence starting D sampled gaps later, every query through the end of the
   observed interval is in the original post's initially blank half-plane.
3. Two matching 2qD-bit read strings steer identical translated motions
   and toggles even if the early motions leave their aligned blank
   half-planes. This accounts for *all* modifications there; no part of
   the old transverse tape has to be stored. On the following full return
   block, agreement supplies the reads, and nonnegative forward drift
   keeps all future copies in the guard. A repeated name exists by finite
   counting.
4. Both matched posts are leading records, so the leading edge itself
   translates by the measured displacement from that post onward. This
   preserves the specified arithmetic progression on the same board,
   independently of any delayed records on the other axis.

This is not a test for an exact binary period: finite historical walls can
hide other marks. Neither an arbitrary periodic read sequence nor an
eventual one-axis record stream is assumed.
