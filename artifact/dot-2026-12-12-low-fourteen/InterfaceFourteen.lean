import LowFourteen

/-!
# Lightweight statement-level compatibility check

`releaseOne` is the right-hand side of `singleBlackAt` in
`SingleBlackTheorem.lean`. The premise below is a theorem argument,
never an axiom. This module does not load the singleton case family.
-/
namespace LangtonsAnt.LowBlack

private def releaseOne (p : Point) (d : Direction) (q : Point) : State :=
  { board := fun x => decide (x = q), pos := p, dir := d }

example (h : ∀ p d q, EventuallyStandard (releaseOne p d q)) (s : State) : Floor s 14 :=
  eventual_fourteen_of_single s h

end LangtonsAnt.LowBlack

