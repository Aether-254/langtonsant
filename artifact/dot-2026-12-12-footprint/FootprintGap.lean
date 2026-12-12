import TenCapFast

namespace LangtonsAnt.WidthTen

/-- A width bound on samples in a fresh crossed rectangle need not supply
a lower offset. The minimum sampled level is enough. -/
theorem rectangle_diameter_standard_of_footprint
    {D : Row → Prop} {X cap : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k cap) (hc : 0 ≤ cap)
    (hw : s.pos.1 < X) (hb : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : X+cap+4 ≤ (run s N).pos.1)
    (hd : ∀ i j, Seen s X (X+cap+4) N i → Seen s X (X+cap+4) N j →
      weight (run s j).pos ≤ weight (run s i).pos+11) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  let samples := (List.range (N+1)).filter (fun j => decide
    (X-1 ≤ (run s j).pos.1 ∧ (run s j).pos.1 ≤ X+cap+4))
  let ys := samples.map (fun j => weight (run s j).pos)
  have hm (j : Nat) : j ∈ samples ↔ Seen s X (X+cap+4) N j := by
    simp only [samples,List.mem_filter,List.mem_range,decide_eq_true_eq,Seen]
    omega
  have hyn (j : Nat) (hj : Seen s X (X+cap+4) N j) : weight (run s j).pos ∈ ys :=
    List.mem_map.mpr ⟨j,(hm j).2 hj,rfl⟩
  have hband : ∃ B : Int, RectangleGuard s X (X+cap+4) B (B+11) N := by
    by_cases hy : ys = []
    · refine ⟨0,fun j hj hl hh => ?_⟩
      have h := hyn j ⟨hj,hl,hh⟩
      rw [hy] at h
      exact (List.not_mem_nil h).elim
    · let B := ys.min hy
      have hB : B ∈ ys := List.min_mem hy
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hB
      refine ⟨B,fun j hj hl hh => ⟨List.min_le_of_mem (hyn j ⟨hj,hl,hh⟩),?_⟩⟩
      rw [← heq]
      exact hd i j ((hm i).1 hi) ⟨hj,hl,hh⟩
  obtain ⟨B,hB⟩ := hband
  exact rectangle_eleven_standard_of_footprint hr hu hf hc hw (fun p hp _ _ => hb p hp) hB he

/-- If the guarded crossing is not standard, every such fresh rectangle
must show transverse oscillation at least twelve in the observed prefix. -/
theorem nonstandard_gap_of_footprint
    {D : Row → Prop} {X cap : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k cap) (hc : 0 ≤ cap)
    (hw : s.pos.1 < X) (hb : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : X+cap+4 ≤ (run s N).pos.1)
    (hn : ¬ ∃ T, StandardHighwayFrom s T (2,-2)) :
    ∃ i j, Seen s X (X+cap+4) N i ∧ Seen s X (X+cap+4) N j ∧
      weight (run s i).pos+12 ≤ weight (run s j).pos := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply rectangle_diameter_standard_of_footprint hr hu hf hc hw hb he
  intro i j hi hj
  have : ¬ weight (run s i).pos+12 ≤ weight (run s j).pos := fun hh => h ⟨i,j,hi,hj,hh⟩
  omega

#print axioms rectangle_diameter_standard_of_footprint
#print axioms nonstandard_gap_of_footprint

end LangtonsAnt.WidthTen
