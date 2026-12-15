import LagoonLedger
import TwinGeometry

/-!
# Tag of a charged prefix in the two-lane projection

The outer face of a wall has no incidences. Facing tags coincide across
each two-cut gap. Hence the inward tag at every even depth is just
one plus the accumulated odd-layer mass modulo two, on either side.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open TwoCellDiagonal OddTransit Wall
variable (w : Word)

theorem cross_pressure (s : Bool) (d : Nat) :
    w.cross s d = Pressure.count w.P w.read (w.layerAt s d) (!s) := by
  rw [cross_count,Pressure.count,Spark.traffic,layerPhases,
    ← List.countP_eq_length_filter,List.countP_filter]
  apply List.countP_congr
  intro i _
  cases s <;> cases he : beta w.read i <;>
    simp [isCross,he]

theorem front_pressure (s : Bool) {d : Nat} (hd : 0 < d) (hw : d ≤ w.span) :
    w.cross s (d-1) = Pressure.count w.P w.read (w.layerAt s d) s := by
  have he : w.layerAt (!s) (w.span-d) = w.layerAt s d := by
    have := w.span_cast
    cases s <;> simp [layerAt] <;> omega
  rw [cross_opposite w s (n:=w.span-d) (by omega),cross_pressure,he,Bool.not_not]

theorem charge_pair (s : Bool) {k : Nat} (hk : 0<k) (hw : k ≤ w.span) :
    w.mass s (k+1) = w.mass s (k-1) + visits w.P w.read (w.layerAt s k) := by
  have h := w.cross_pair s hk hw
  rw [mass_step,visits,← h,← Nat.add_assoc,← w.mass_step s (k-1),Nat.sub_add_cancel hk]

theorem cross_ratio (s : Bool) {k : Nat} (hk : 0<k) (hw : k < w.span) :
    w.cross s (k-1) ≤ 3*w.cross s k+2 := by
  have hpos := w.cross_pos s hw
  rw [w.cross_pressure,← Pressure.face_total w] at hpos
  have hi := (Peek.first_ok (Pressure.match_faces w s (w.layerAt s k))
    (Pressure.face_valid w _ _) (Pressure.face_valid w _ _) hpos).2
  rw [Pressure.face_total,Pressure.face_total,← w.front_pressure s hk (by omega),
    ← w.cross_pressure] at hi
  unfold Peek.pace at hi
  omega

theorem outer_zero (s : Bool) :
    Pressure.count w.P w.read (w.layerAt s 0) s = 0 := by
  rw [← Pressure.transfer_count w s (w.layerAt s 0)]
  have he : layerPhases w.P w.read (w.layerAt s 0 + sign s) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨ha,hb⟩ := mem_layerPhases.mp hi
    have := botLayer_le_layer (w:=w.read) ha
    have := layer_le_topLayer (w:=w.read) ha
    cases s <;> simp [layerAt,sign] at hb <;> omega
  simp [Pressure.count,Spark.traffic,he]

theorem tag_zero (s : Bool) :
    Lagoon.tag w (w.layerAt s 0) s = 1 := by
  have ht := Pressure.face_total w s (w.layerAt s 0)
  have hv := Pressure.face_valid w s (w.layerAt s 0)
  rw [w.outer_zero s] at ht
  unfold Peek.total at ht
  unfold Peek.valid at hv
  rw [Lagoon.tag,w.outer_zero s,Harbor.mark]
  omega

theorem tag_opposite (s : Bool) (t : Int) :
    (Lagoon.tag w t s + Lagoon.tag w t (!s))%2 = visits w.P w.read t%2 := by
  cases s
  · rw [Bool.not_false,Nat.add_comm];exact Lagoon.parity w t
  · exact Lagoon.parity w t

theorem tag_charge (s : Bool) {d : Nat} (hd : d ≤ w.span) (he : d%2=0) :
    Lagoon.tag w (w.layerAt s d) (!s) = (w.mass s (d+1)+1)%2 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have ht := w.tag_opposite s (w.layerAt s d)
    have hlt : Lagoon.tag w (w.layerAt s d) (!s) < 2 := Nat.mod_lt _ (by decide)
    by_cases h : d=0
    · subst d
      have ha : Pressure.count w.P w.read (w.layerAt s 0) s +
          Pressure.count w.P w.read (w.layerAt s 0) (!s) =
          visits w.P w.read (w.layerAt s 0) := Spark.total _ _ _ _ _
      rw [w.outer_zero,← w.cross_pressure] at ha
      rw [w.tag_zero] at ht
      rw [w.mass_step,Word.mass,w.cost_zero,w.cost_zero]
      omega
    obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
    have hb := ih k (by omega) (by omega) (by omega)
    have hp := Lagoon.opposite w (w.layerAt s k) (!s)
    rw [Bool.not_not,show Light.neighbor (w.layerAt s k) (!s) = w.layerAt s (k+2)
      by cases s <;> simp [Light.neighbor,layerAt] <;> omega] at hp
    rw [← hp,hb] at ht
    rw [w.charge_pair s (by omega) hd,show k+2-1=k+1 by omega]
    omega

end LangtonsAnt.RankPorts.TwinWall.Word
