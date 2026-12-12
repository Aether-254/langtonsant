import StripOccupancy

namespace LangtonsAnt.StripRow

/-- Either the ant exits the three-column band, or it leaves any
prescribed vertical distance R from its starting row within 20R+4
steps. No finite-support assumption. -/
theorem band_or_longitudinal_radius (s : State) (X : Int) {R : Nat} (hR : 0 < R) :
    ∃ i, i≤20*R+4 ∧
      ((run s i).pos.1 < X-1 ∨ X+1 < (run s i).pos.1 ∨
        R < ((run s i).pos.2-s.pos.2).natAbs) := by
  obtain ⟨i,hi,h⟩ := rectangle_escape s X (s.pos.2-(R:Int)) (2*R+1) (by omega)
  refine ⟨i,by omega,?_⟩
  omega

/-- A lower bound on the largest longitudinal excursion observed by a
given time, as long as every observed position stays in the band. -/
theorem longitudinal_radius_before {s : State} {X : Int} {n : Nat}
    (hb : Band X s (n+1)) {R : Nat} (hR : 0<R) (hn : 20*R+4≤n) :
    ∃ i≤n, R < ((run s i).pos.2-s.pos.2).natAbs := by
  obtain ⟨i,hi,h⟩ := band_or_longitudinal_radius s X hR
  have hh := hb i (by omega)
  exact ⟨i,by omega,by omega⟩

#print axioms band_or_longitudinal_radius
#print axioms longitudinal_radius_before

end LangtonsAnt.StripRow
