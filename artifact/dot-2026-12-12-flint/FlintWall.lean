import FlintCharge

/-!
# No inward loss at the boundary payment

For a singleton wall, the launch and its immediate return share a
lane; the side visit does not. If the inner odd row has exactly five
visits, its one unpaid white is either that return or the side visit.
In both cases it faces the wall, so the interior-facing charge is zero.
-/

namespace LangtonsAnt.OddTransit.Flint
open TwoCellDiagonal Wall Light
variable {P : Nat} {r : Nat → Bool} {b : Bool} {i : Nat}

theorem singleton_inward (s : Single P r b i) (hw : 4 ≤ layerWidth P r)
    (hc : visits P r (row P r b 2) ≤ 5) :
    FourLabel P r (row P r b 2) (!b) := by
  have hl : botLayer P r < row P r b 2 := by
    unfold layerWidth at hw; cases b <;> simp [row] <;> omega
  have hu : row P r b 2 < topLayer P r := by
    unfold layerWidth at hw; cases b <;> simp [row] <;> omega
  have ht : row P r b 2 % 2 = 1 := by
    have := topLayer_odd_of_layer_zero s.word s.zero
    have := botLayer_odd_of_layer_zero s.word s.zero
    cases b <;> simp [row] <;> omega
  rcases face_or_last s.word s.zero hl hu ht hc with all|⟨x,hx,cx,last,hface⟩
  · exact all _
  have hm := mem_layerPhases.mpr ⟨s.launch_lt,s.launch_level⟩
  have hb := mem_layerPhases.mpr ⟨s.back_lt,s.back_level⟩
  have cl := s.launch_black
  have cb := s.back_white
  obtain ⟨u,hu',cu,pu⟩ := white_predecessor s.word s.zero hm cl
  obtain ⟨j,hj,aj,bj⟩ := through s.word s.zero hl hu (!b)
  have cj := black_of_through hj ht aj bj
  obtain ⟨v,hv,cv,pv⟩ := white_predecessor s.word s.zero hj cj
  have diff : j ≠ launch P i := by
    intro he
    unfold beta at bj
    rw [he,s.launch_out] at bj
    cases b <;> contradiction
  have uv : u ≠ v := by
    rintro rfl
    exact diff (predecessor_injective s.word (mem_layerPhases.mp hj).1 s.launch_lt pv pu)
  have xu : x ≠ u := by
    rintro rfl
    exact last _ hm cl pu
  have xv : x ≠ v := by
    rintro rfl
    exact last _ hj cj pv
  have cover (a : Nat) (ha : a ∈ layerPhases P r (row P r b 2)) :
      a=launch P i ∨ a=j ∨ a=u ∨ a=v ∨ a=x := by
    apply Classical.byContradiction
    intro hn
    have nd : [a,launch P i,j,u,v,x].Nodup := by
      simp;grind (splits := 24)
    have hs : [a,launch P i,j,u,v,x] ⊆ layerPhases P r (row P r b 2) := by
      intro y hy
      simp at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have hh : 6 ≤ visits P r (row P r b 2) := nd.length_le_of_subset hs
    omega
  have bu : back P i ≠ u := by
    intro he
    have h₁ := pu.2
    rw [← he,s.back_rank] at h₁
    omega
  have e : beta r x = b := by
    by_cases bx : back P i = x
    · unfold beta
      rw [← bx,s.back_out];cases b <;> rfl
    have bv : back P i = v := by
      have := cover _ hb
      grind
    have vb : Drift.SameClass (wordDrift P r) (wordPos r v) (wordPos r (launch P i)) :=
      bv ▸ s.back_same
    have jc := pv.1.symm.trans vb
    have se := s.side_separate
    have eq : side P i = x := by
      rcases cover _ (mem_layerPhases.mpr ⟨s.side_lt,s.side_level⟩) with he|he|he|he|he
      · rw [he] at se;exact (se (Drift.SameClass.refl _ _)).elim
      · rw [he] at se;exact (se jc).elim
      · rw [he] at se;exact (se pu.1).elim
      · rw [he] at se;exact (se vb).elim
      · exact he
    have ha : inDir r x = west b := by
      rw [← eq]
      exact (inDir_nextPhase s.word.1 s.echo_lt).trans s.echo_out
    unfold beta outDir
    rw [ha,cx];cases b <;> rfl
  rw [e] at hface
  exact hface

theorem end_charge (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : 4 ≤ layerWidth P r) (b : Bool) :
    18 + coin P r (row P r b 2) (!b) ≤
      3*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  have hs : 6 ≤ visits P r (row P r b 0)+visits P r (row P r b 2) :=
    six h hz (lanes h hz) hw b
  by_cases he : 7 ≤ visits P r (row P r b 0)+visits P r (row P r b 2)
  · have := at_most P r (row P r b 2) (!b)
    omega
  have hz₀ : 0 < visits P r (row P r b 0) := by
    obtain ⟨j,hj,ej⟩ : ∃ j < P, layer (wordPos r j) = row P r b 0 := by
      cases b
      · simpa [row] using exists_botLayer_phase (w:=r) h.period_pos
      · simpa [row] using exists_topLayer_phase (w:=r) h.period_pos
    exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨hj,ej⟩)
  suffices hf : FourLabel P r (row P r b 2) (!b) by
    rw [(none_iff (by omega) _).mpr hf];omega
  rcases one_or_two h hz b with ⟨i,s⟩|h₂
  · exact singleton_inward s hw (by omega)
  · have hl : botLayer P r < row P r b 2 := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have hu : row P r b 2 < topLayer P r := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have ht : row P r b 2 % 2 = 1 := by
      have := topLayer_odd_of_layer_zero h hz
      have := botLayer_odd_of_layer_zero h hz
      cases b <;> simp [row] <;> omega
    unfold visits at *
    obtain ⟨z⟩ := extract h hz hl hu ht (by omega)
    exact ⟨z.face _⟩

end LangtonsAnt.OddTransit.Flint
