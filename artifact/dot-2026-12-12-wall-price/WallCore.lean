import WallSquare
import UnitDiagonal

/-!
# Paying both walls, including the overlapping small widths

When the span is four, the two first interior odd rows coincide. In
that case examine the two launch classes together instead of charging
the same interior visits twice.
-/
namespace LangtonsAnt.OddTransit.Wall
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {b : Bool} {i j : Nat}

theorem lanes (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    2 ≤ (wordDrift P r).1.natAbs := by
  have hn := h.2.1
  have hu := UnitDiagonal.consistentWord_not_unitDiagonal' h
  unfold UnitDiagonal.UnitDiagonalDrift at hu
  unfold layer weight at hz
  apply Classical.byContradiction
  intro no
  by_cases hx : (wordDrift P r).1 = 0
  · exact hn (Prod.ext hx (by simp; omega))
  · apply hu
    omega

theorem one_or_two (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) (b : Bool) :
    (∃ i, Single P r b i) ∨ 2 ≤ (layerPhases P r (row P r b 0)).length := by
  obtain ⟨i,hi,he⟩ : ∃ i < P, layer (wordPos r i) = row P r b 0 := by
    cases b
    · simpa [row] using exists_botLayer_phase (w:=r) h.period_pos
    · simpa [row] using exists_topLayer_phase (w:=r) h.period_pos
  by_cases hs : ∀ j, j < P → layer (wordPos r j) = row P r b 0 → j = i
  · exact .inl ⟨i,h,hz,lanes h hz,hi,he,hs⟩
  · obtain ⟨j,hj,ej,ne⟩ : ∃ j, j < P ∧ layer (wordPos r j) = row P r b 0 ∧ j ≠ i := by
      apply Classical.byContradiction
      intro no
      exact hs fun j hj ej => Classical.byContradiction fun ne => no ⟨j,hj,ej,ne⟩
    have hn : [j,i].Nodup := by simp [ne]
    right
    exact hn.length_le_of_subset (by
      intro a ha; simp at ha
      rcases ha with rfl|rfl
      · exact mem_layerPhases.mpr ⟨hj,ej⟩
      · exact mem_layerPhases.mpr ⟨hi,he⟩)

theorem width_two (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : layerWidth P r = 2) (b : Bool) :
    2 ≤ (layerPhases P r (row P r b 0)).length := by
  rcases one_or_two h hz b with ⟨i,s⟩ | hs
  · have hc := s.launch_black
    have he := s.launch_level
    unfold layerWidth at hw
    cases b
    · have ht : layer (wordPos r (launch P i)) = topLayer P r := by simp [row] at he; omega
      rw [(topLayer_phase_rigid_of_layer_zero h hz s.launch_lt ht).2.1] at hc
      contradiction
    · have hb : layer (wordPos r (launch P i)) = botLayer P r := by simp [row] at he; omega
      rw [(botLayer_phase_rigid_of_layer_zero h hz s.launch_lt hb).2.1] at hc
      contradiction
  · exact hs

theorem Single.three (s : Single P r b i) :
    ∃ l : List Nat, l.length = 3 ∧ l.Nodup ∧ l ⊆ layerPhases P r (row P r b 2) ∧
      ∀ a ∈ l, Drift.SameClass (wordDrift P r) (wordPos r a) (wordPos r (launch P i)) := by
  have hm := mem_layerPhases.mpr ⟨s.launch_lt,s.launch_level⟩
  have hb := mem_layerPhases.mpr ⟨s.back_lt,s.back_level⟩
  obtain ⟨u,hu,_,pu⟩ := white_predecessor s.word s.zero hm s.launch_black
  refine ⟨[launch P i,back P i,u],rfl,?_,?_,?_⟩
  · have hl : launch P i ≠ back P i := by
      intro he; have := s.back_rank; rw [he] at this; omega
    have hu₁ : launch P i ≠ u := by intro he; have := pu.2; rw [he] at this; omega
    have hu₂ : back P i ≠ u := by intro he; have := pu.2; rw [← he,s.back_rank] at this; omega
    simp [hl,hu₁,hu₂]
  · intro a ha; simp at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  · intro a ha; simp at ha
    rcases ha with rfl|rfl|rfl
    · exact Drift.SameClass.refl _ _
    · exact s.back_same
    · exact pu.1

/-- Opposite singleton walls send six distinct visits to their
    common interior odd row. If the launch classes agree, the two
    side visits are still distinct by their incoming headings. -/
theorem shared_middle (s : Single P r true i) (t : Single P r false j)
    (he : row P r true 2 = row P r false 2) :
    6 ≤ (layerPhases P r (row P r true 2)).length := by
  by_cases hc : Drift.SameClass (wordDrift P r) (wordPos r (launch P i)) (wordPos r (launch P j))
  · let same (a : Nat) := Drift.SameClass (wordDrift P r) (wordPos r a) (wordPos r (launch P j))
    have sa : same (launch P i) := hc
    have sb : same (back P i) := s.back_same.trans hc
    have ta : same (launch P j) := Drift.SameClass.refl _ _
    have tb : same (back P j) := t.back_same
    have ns : ¬same (side P i) := fun h => s.side_separate (h.trans hc.symm)
    have nt : ¬same (side P j) := t.side_separate
    have sd : inDir r (side P i) = .west :=
      (inDir_nextPhase s.word.1 s.echo_lt).trans s.echo_out
    have td : inDir r (side P j) = .east :=
      (inDir_nextPhase t.word.1 t.echo_lt).trans t.echo_out
    have so₁ : outDir r (launch P i) = .north := s.launch_out
    have so₂ : outDir r (back P i) = .north := s.back_out
    have to₁ : outDir r (launch P j) = .south := t.launch_out
    have to₂ : outDir r (back P j) = .south := t.back_out
    have sc₁ := s.launch_black
    have sc₂ := s.back_white
    have tc₁ := t.launch_black
    have tc₂ := t.back_white
    have hn : [launch P i,back P i,side P i,launch P j,back P j,side P j].Nodup := by
      simp; grind (splits := 20)
    exact hn.length_le_of_subset (by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
      · exact mem_layerPhases.mpr ⟨s.launch_lt,s.launch_level⟩
      · exact mem_layerPhases.mpr ⟨s.back_lt,s.back_level⟩
      · exact mem_layerPhases.mpr ⟨s.side_lt,s.side_level⟩
      · exact mem_layerPhases.mpr ⟨t.launch_lt,t.launch_level.trans he.symm⟩
      · exact mem_layerPhases.mpr ⟨t.back_lt,t.back_level.trans he.symm⟩
      · exact mem_layerPhases.mpr ⟨t.side_lt,t.side_level.trans he.symm⟩)
  · obtain ⟨u,lu,nu,su,cu⟩ := s.three
    obtain ⟨v,lv,nv,sv,cv⟩ := t.three
    rw [← he] at sv
    have hn : (u ++ v).Nodup := List.nodup_append.mpr ⟨nu,nv,by
      rintro a ha _ hb rfl
      exact hc ((cu a ha).symm.trans (cv a hb))⟩
    have hs : u ++ v ⊆ layerPhases P r (row P r true 2) := by
      intro a ha
      exact (List.mem_append.mp ha).elim (@su a) (@sv a)
    have le := hn.length_le_of_subset hs
    rw [List.length_append,lu,lv] at le
    exact le

theorem width_four (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : layerWidth P r = 4) :
    8 ≤ (layerPhases P r (botLayer P r)).length +
      (layerPhases P r (botLayer P r + 2)).length +
      (layerPhases P r (topLayer P r)).length := by
  have a := six h hz (lanes h hz) (by omega) true
  have d := six h hz (lanes h hz) (by omega) false
  have he : row P r true 2 = row P r false 2 := by
    unfold layerWidth at hw; simp [row];omega
  rw [he] at a
  simp only [row, Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.add_zero] at a d
  rcases one_or_two h hz true with ⟨i,s⟩ | hs
  · rcases one_or_two h hz false with ⟨j,t⟩ | ht
    · have hm := shared_middle s t he
      rw [he] at hm
      have hu := List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
      have hl := List.length_pos_of_mem (mem_layerPhases.mpr ⟨t.phase,t.level⟩)
      simp [row] at hm hu hl
      omega
    · simp [row] at ht;omega
  · simp [row] at hs;omega

end LangtonsAnt.OddTransit.Wall
