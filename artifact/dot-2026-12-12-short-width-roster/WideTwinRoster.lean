import WideTwinBridge
import TwinCertified
import WideTopDone
import DiagonalCapture

/-! Exact shorter-period candidate widths after the two charged walls.
The surviving widths are necessary, not existence claims. -/
namespace LangtonsAnt.RankPorts

open Packed
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

theorem word_period_dvd_of_span_thirteen {P : Nat} {w : Nat→Bool} {k : Int}
    (hc : ConsistentWord P w) (hd : wordDrift P w=(k,-k))
    (hw : layerWidth P w≤13) : 104∣P := by
  have hp := hc.period_pos
  have hb (n : Nat) :
      botLayer P w≤weight (run (wordRealization P w) n).pos ∧
      weight (run (wordRealization P w) n).pos≤botLayer P w+13 := by
    let u := P*(2*P)+n
    let j := u%P
    have hj : j<P := Nat.mod_lt _ hp
    have he := congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hj))
    have hweight : weight (run (wordRealization P w) n).pos=weight (wordPos w j) := by
      rw [hc.realization_run hp]
      change weight (wordPos (repeatWord P w) u)=_
      rw [repeatWord_position hc.1,show wordPos (repeatWord P w) (u%P)=wordPos w j from he,hd]
      simp [weight,addPoint,scalePoint,Int.mul_neg]
      omega
    have hlo := botLayer_le_layer (w:=w) hj
    have hhi := layer_le_topLayer (w:=w) hj
    change botLayer P w≤weight (wordPos w j) at hlo
    change weight (wordPos w j)≤topLayer P w at hhi
    unfold layerWidth at hw
    omega
  obtain ⟨T,v,hv,hT⟩ := Twelve.Certified.span_thirteen_standard
    (wordRealization_finite P w) (botLayer P w) 0 (fun n _ => hb n)
  exact hT.1.period_dvd_of_diagonal104 hv (hc.realization_highway hp)

open WideSight in
private theorem checked_early_marks (s : Bool) :
    (Query.mk s true).verify 7 start=true := by
  cases s
  · exact Work.accept root_good1
  · exact Work.accept root_good0

theorem exact132_width_fourteen {w : Nat→Bool}
    (hc : ConsistentWord 132 w) (hd : wordDrift 132 w=(2,-2)) :
    layerWidth 132 w=14 := by
  have hu := width132_w16_of_twin checked_early_marks
    (WideSight.Work.accept WideSight.root_good2) TwinWall.lower_checked hc hd
  by_cases hs : layerWidth 132 w≤13
  · have hf := word_period_dvd_of_span_thirteen hc hd hs
    exact False.elim ((by decide : ¬104∣132) hf)
  · omega

theorem exact136_width_fourteen_or_sixteen {w : Nat→Bool}
    (hc : ConsistentWord 136 w) (hd : wordDrift 136 w=(2,-2)) :
    layerWidth 136 w=14 ∨ layerWidth 136 w=16 := by
  have hu := TwinWall.width_le_sixteen hc hd (by decide : 136<140)
  have he := TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd]; rfl)
  by_cases hs : layerWidth 136 w≤13
  · have hf := word_period_dvd_of_span_thirteen hc hd hs
    exact False.elim ((by decide : ¬104∣136) hf)
  · omega

#print axioms word_period_dvd_of_span_thirteen
#print axioms exact132_width_fourteen
#print axioms exact136_width_fourteen_or_sixteen
end LangtonsAnt.RankPorts
