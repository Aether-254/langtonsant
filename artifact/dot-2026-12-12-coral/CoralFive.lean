import GulfFive

/-!
# Five incident whites, one extra on either row

The sparse cycle leaves this case open. The finite proof uses the
ordered two-path decomposition and square tests in Gulf.
-/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Comet Comet.Node Gulf
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def unclassified (l u : List Node) :=
  Gulf.allow Shore.orient false l u &&
    decide (¬ (l=[eta,d,b] ∧ u=[a,zeta]))

set_option maxHeartbeats 1600000 in
theorem floor_checked (p : Bool) :
    Shore.scan unclassified (Shore.pool false p) [] 5=true := by
  rw [show 5=Nat.succ 4 from rfl,Shore.scan]
  cases p <;> simp only [Shore.pool,Bool.false_eq_true,↓reduceIte,List.all_cons,List.all_nil,Bool.and_eq_true]
  all_goals repeat' apply And.intro
  all_goals decide +kernel


end LangtonsAnt.OddTransit.Coral
