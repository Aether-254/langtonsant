import AxialFront168
import FourClock168

namespace LangtonsAnt

private theorem rotate_four_pos {v : Point}
    (hv : v=(4,0) ∨ v=(-4,0) ∨ v=(0,4) ∨ v=(0,-4)) :
    ∃ r : Direction, rotatePoint r v = (4,0) := by
  rcases hv with h|h|h|h
  · exact ⟨.north, by simp [h,rotatePoint]⟩
  · exact ⟨.south, by simp [h,rotatePoint]⟩
  · exact ⟨.east, by simp [h,rotatePoint]⟩
  · exact ⟨.west, by simp [h,rotatePoint]⟩

private theorem tail_at_origin {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) : HighwayFrom (run s T) 0 P v := by
  intro n _
  simp only [← run_add]
  simpa only [Nat.add_assoc] using h (T+n) (Nat.le_add_right T n)

theorem HighwayFrom.axial_east_front_below_172 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<172)
    (ha : v.1=0 ∨ v.2=0) :
    P=168 ∧ ∃ r : Direction, rotatePoint r v=(4,0) ∧
      HighwayFrom (rotateState r (run s T)) 0 168 (4,0) ∧
      FiniteSupport (rotateState r (run s T)).board ∧
      (let q := rotateState r (run s T)
       let a := FreshPieces.fourPhases q 168 0 true
       let b := FreshPieces.fourPhases q 168 1 true
       let c := FreshPieces.fourPhases q 168 2 true
       let d := FreshPieces.fourPhases q 168 3 true
       FreshPieces.posRot a.length b.length c.length d.length = true) := by
  obtain ⟨h168,hv⟩ := h.axial_front_below_172 hf hp hP ha
  obtain ⟨r,hr⟩ := rotate_four_pos hv
  have h0 := (tail_at_origin h).rotate r
  rw [h168,hr] at h0
  have hf0 := finiteSupport_rotate (finiteSupport_run s hf T) r
  exact ⟨h168,r,hr,h0,hf0,FreshPieces.phase_roster_168 _ hf0 h0⟩

#print axioms HighwayFrom.axial_east_front_below_172
end LangtonsAnt
