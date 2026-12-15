import LagoonRevenue

/-!
# The tag transported across arbitrary faces

The tag does not require a light row. It uses the parity of both
ports on one lane, corrected by the crossing charge. Adjacent odd
rows have equal facing tags. A row of odd mass has distinct tags.
-/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Wall RankPorts RankPorts.Pressure
open Ray (Roster)
open Light (neighbor)
open Harbor (mark)
variable (w : TwinWall.Word)

def tag (t : Int) (s : Bool) :=
  (mark (face w s t) + count w.P w.read t s + 1)%2

theorem low_tag {t : Int} (q : Roster w.P w.read t) (s : Bool) :
    tag w t s = Harbor.tag q s := by
  rw [tag,Harbor.first_lane w q s,q.charge,Harbor.tag]
  omega

theorem equal (t : Int) :
    tag w t true = tag w (t+2) false := by
  have hl := Harbor.parity_step w true t
  have hh := Harbor.parity_step w false (t+2)
  have he := Harbor.through w false (t+1)
  simp only [Bool.not_true,sign,Bool.not_false,↓reduceIte,Bool.false_eq_true,
    show t+2+(-1)=t+1 by omega] at hl hh he
  unfold tag
  omega

theorem opposite (t : Int) (s : Bool) :
    tag w t s = tag w (neighbor t s) (!s) := by
  cases s
  · simpa [neighbor] using (equal w (t-2)).symm
  · exact equal w t

theorem parity (t : Int) : (tag w t true + tag w t false)%2 = visits w.P w.read t%2 := by
  have ht : count w.P w.read t true + count w.P w.read t false = visits w.P w.read t :=
    Spark.total _ _ _ _ true
  have hx : mark (face w true t) = mark (face w false t) := Harbor.through w true t
  unfold tag
  omega

end LangtonsAnt.OddTransit.Lagoon
