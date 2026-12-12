# At least six extra marks over a standard reversed core

In namespace `LangtonsAnt.LowBlack`, let c be a cluster of cofinal
snapshots with fixed pose, k black cells at most, and m persistent
black cells on a finite-support orbit.

* `Cluster.standard_deficit`: if **the reversed core**, not the observed
  orbit, is eventually standard, then m+6 ≤ k.
* `Cluster.guarded_deficit` uses only escape in both coordinates and
  the late black-turn corner obstruction. `guard_of_word` derives the
  latter from the certified turn word alone.
* `Cluster.empty_six` gives k ≥ 6 unconditionally for a blank core.
* `Cluster.singleton_obstruction`: a cofinal cluster of at most five
  black cells must have exactly one persistent mark and its reversed
  singleton state cannot be eventually standard.
* `eventual_six_of_single`: supplying the **statement** of the release
  theorem `singleBlackAt_standard` therefore gives a black floor of
  six on every orbit. This application is conditional in this packet.
  The lightweight checker does not rebuild the large singleton family.

## Geometry

Each closed quadrant at the repeated pose must eventually contain an
extra mark. A second agreement on the whole quadrant with the core would
contradict the equal-pose quadrant-change theorem. Stabilization lets us
choose these marks outside any prescribed finite square. Consequently
each closed half-plane through the pose contains at least two extra
marks: take its two quadrant witnesses, and if they coincide on the
common ray, use the distant-stripe partner rule.

Now two different distant occupied columns on the same side would
cost four extra marks, plus two on the opposite side. The same argument
applies to rows. With at most five extra marks, every sufficiently
distant occupied line is therefore extremal on its side. The first
reverse blocker of any core escaping in both coordinates would be a
corner of a bounding box containing the initial support, the selected
support and both endpoint poses. The trace hull keeps the entire
reverse segment inside. The late black-turn guard forbids this contact.

## Check

From the release root, run
`bash artifact/dot-2026-12-12-low-six/check.sh` with Lean 4.36.0.
This uses the same sibling sources as low-five plus that packet itself.
The public theorems are audited after compilation.

In an environment with `SingleBlackTheorem` built, the intended further
application (not part of this packet's lightweight check) is:

```lean
import SingleBlackTheorem
import LowSix

namespace LangtonsAnt.LowBlack
example (s : State) : Floor s 6 :=
  eventual_six_of_single s singleBlackAt_standard
end LangtonsAnt.LowBlack
```

No pointwise divergence or global highway theorem is claimed.
