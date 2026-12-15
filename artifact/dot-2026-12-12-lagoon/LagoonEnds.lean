import LagoonLedger

/-!
# The exposed two-lane parity rule

The outward face has no visits at the wall. Its tag on the inward
face is therefore the parity of the wall count plus one. Transporting
the tag two steps bounds the cost not already owed to the interior.
-/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Wall RankPorts RankPorts.Pressure
open Light (neighbor)
open Ray (Low roster Roster)
open Harbor (mark)
variable (w : TwinWall.Word) {b : Bool}

theorem wall_tag (b : Bool) :
    tag w (row w.P w.read b 0) (!b) = (visits w.P w.read (row w.P w.read b 0)+1)%2 := by
  let t := row w.P w.read b 0
  have zero : w.pins b t=(fun _ _ => []) := w.front_zero b
  have hz : count w.P w.read t b=0 := by
    rw [← face_total,face,zero]
    rfl
  have hm : mark (face w b t)=0 := by rw [face,zero];rfl
  have hv : count w.P w.read t b + count w.P w.read t (!b) = visits w.P w.read t :=
    Spark.total _ _ _ _ b
  change tag w t (!b)=_
  rw [tag,← Harbor.through w b t,hm]
  change _ = (visits w.P w.read t+1)%2
  omega

theorem outer_tag (q : Roster w.P w.read (row w.P w.read b 2)) :
    Harbor.tag q b=(visits w.P w.read (row w.P w.read b 0)+1)%2 := by
  rw [←low_tag w q,opposite,
    show neighbor (row w.P w.read b 2) b = row w.P w.read b 0 by
      cases b <;> simp [neighbor,row] <;> omega]
  exact wall_tag w b

theorem retain (q : Roster w.P w.read (row w.P w.read b 2)) :
    4+cost q (!b) ≤ visits w.P w.read (row w.P w.read b 0)+visits w.P w.read (row w.P w.read b 2) := by
  have hz : layer (wordDrift w.P w.read)=0 := by rw [w.drift];rfl
  have hp := Pelagic.outside w.ok hz q
  have hx := Pelagic.crowded_wall w.ok hz (by rw [w.drift];decide) q
  have ht := outer_tag w q
  have hm := q.count
  have hc := q.total_eq
  unfold cost fee
  unfold Harbor.tag Peek.bit at ht
  cases b <;> cases ha : q.align <;>
    simp only [ha,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true] at ht hx ⊢ <;> grind

theorem ends (hw : 4 ≤ layerWidth w.P w.read) : (ledger w).Ends 4 := by
  intro b
  rw [Nat.one_mul]
  change 4 + ticket w (row w.P w.read b 2) (!b) ≤ _
  by_cases hv : visits w.P w.read (row w.P w.read b 2) ≤ 7
  · have hl : botLayer w.P w.read < row w.P w.read b 2 := by
      unfold layerWidth at hw;cases b <;> simp [row] <;> omega
    have hu : row w.P w.read b 2 < topLayer w.P w.read := by
      unfold layerWidth at hw;cases b <;> simp [row] <;> omega
    have ht : row w.P w.read b 2 % 2 = 1 := by
      have := TwoCellDiagonal.topLayer_odd w.ok w.drift
      have := TwoCellDiagonal.botLayer_odd w.ok w.drift
      cases b <;> simp [row] <;> omega
    have low : Low w.P w.read (row w.P w.read b 2) :=
      ⟨hv,roster w.ok (by rw [w.drift];rfl) hl hu ht hv⟩
    rw [low_ticket w low]
    exact retain w _
  · have hp : 0 < visits w.P w.read (row w.P w.read b 0) := by
      rcases one_or_two w.ok (by rw [w.drift];rfl) b with ⟨_,s⟩|h₂
      · exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
      · change 2 ≤ visits w.P w.read (row w.P w.read b 0) at h₂
        omega
    have := (range w (row w.P w.read b 2) (!b)).2
    omega

theorem two {P : Nat} {r : Nat → Bool} (h : ConsistentWord P r)
    (hd : wordDrift P r=(2,-2)) :
    6*layerWidth P r ≤ (P:Int)+8 := by
  obtain ⟨u,rfl,rfl,_⟩ := TwinWall.choose h hd true 0 (by
    have := layerWidth_ge_two_of_layer_zero h (by rw [hd];rfl)
    omega)
  have hz : layer (wordDrift u.P u.read)=0 := by rw [hd];rfl
  have hh := layerWidth_even_of_layer_zero h hz
  by_cases hw : 6 ≤ layerWidth u.P u.read
  · have := (ledger u).half h hz hw (B:=4) (ends u (by omega))
    omega
  · have := h.four_mul_driftL1_le h.period_pos
    rw [hd] at this
    unfold driftL1 at this
    omega

end LangtonsAnt.OddTransit.Lagoon
