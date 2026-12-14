import RayRevenue

/-!
# The inward price at the wall

For a singleton wall, either the immediate return or the side phase
is an unmatched white pointing back at the wall. Only one of them
could be the predecessor of the non-launch transit. Hence a wall and
its next odd row pay seventeen units after settling the inward price.
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool} {i : Nat}

theorem outward (s : Single P r b i) (q : Roster P r (row P r b 2)) :
    0 < (q.extra b).length := by
  let paired (j : Nat) := Drift.SameClass (wordDrift P r) (wordPos r j) (wordPos r (launch P i))
  have hl := q.dark _ (mem_layerPhases.mpr ⟨s.launch_lt,s.launch_level⟩) s.launch_black
  have hb := mem_layerPhases.mpr ⟨s.back_lt,s.back_level⟩
  have cb := s.back_white
  have P₁ (j : Nat) (hj : predecessor P r j (back P i)) :
      paired j ∧ j≠launch P i := by
    refine ⟨hj.1.symm.trans s.back_same,?_⟩
    rintro rfl
    have h₁ := hj.2
    rw [s.back_rank] at h₁
    omega
  by_cases used : back P i=q.wu ∨ back P i=q.wd
  · have all : paired q.up ∧ paired q.down := by
      rcases used with u|u
      · have a := P₁ q.up (by rw [u];exact q.wu_pre)
        have e : launch P i=q.down := by grind
        exact ⟨a.1,by rw [← e];exact Drift.SameClass.refl _ _⟩
      · have a := P₁ q.down (by rw [u];exact q.wd_pre)
        have e : launch P i=q.up := by grind
        exact ⟨by rw [← e];exact Drift.SameClass.refl _ _,a.1⟩
    have free {j : Nat} (p : paired j) : side P i ≠ j := by
      intro e
      exact s.side_separate (e.symm ▸ p)
    have f₁ := free all.1
    have f₂ := free all.2
    have f₃ := free (q.wu_pre.1.trans all.1)
    have f₄ := free (q.wd_pre.1.trans all.2)
    have hm := mem_layerPhases.mpr ⟨s.side_lt,s.side_level⟩
    have ci : r (side P i)=false := by
      cases e : r (side P i)
      · rfl
      · exact ((q.dark _ hm e).elim f₁ f₂).elim
    have ha : inDir r (side P i)=west b :=
      (inDir_nextPhase s.word.1 s.echo_lt).trans s.echo_out
    have hs : beta r (side P i)=b := by
      unfold beta outDir
      rw [ha,ci];cases b <;> rfl
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm,by simp [f₁,f₂,f₃,f₄,hs]⟩)
  · have ha : beta r (back P i)=b := by
      unfold beta
      rw [s.back_out];cases b <;> rfl
    have h₁ : back P i ≠ q.up := by intro he;rw [he,q.up_black] at cb;contradiction
    have h₂ : back P i ≠ q.down := by intro he;rw [he,q.down_black] at cb;contradiction
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hb,by simp [h₁,h₂,ha];grind⟩)

theorem inward_price (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : 4 ≤ layerWidth P r) (b : Bool) :
    17 + ticket P r (row P r b 2) (!b) ≤
      5*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  have hs : 6 ≤ visits P r (row P r b 0) + visits P r (row P r b 2) := six h hz (lanes h hz) hw b
  by_cases hg : 8 ≤ visits P r (row P r b 0) + visits P r (row P r b 2)
  · have := ticket_range P r (row P r b 2) (!b)
    omega
  have hv : visits P r (row P r b 2) ≤ 7 := by omega
  have hl : botLayer P r < row P r b 2 := by
    unfold layerWidth at hw;cases b <;> simp [row] <;> omega
  have hu : row P r b 2 < topLayer P r := by
    unfold layerWidth at hw;cases b <;> simp [row] <;> omega
  have ht : row P r b 2 % 2 = 1 := by
    have := topLayer_odd_of_layer_zero h hz
    have := botLayer_odd_of_layer_zero h hz
    cases b <;> simp [row] <;> omega
  have low : Low P r (row P r b 2) := ⟨hv,roster h hz hl hu ht hv⟩
  let q := Classical.choice low.2
  rw [low_ticket low]
  change 17 + q.price (!b) ≤ _
  have total := q.total
  have hex : 6 + (q.extra (!b)).length ≤
      visits P r (row P r b 0) + visits P r (row P r b 2) := by
    rcases one_or_two h hz b with ⟨i,s⟩|h₂
    · have := outward s q
      have hm : 0 < visits P r (row P r b 0) :=
        List.length_pos_of_mem (mem_layerPhases.mpr ⟨s.phase,s.level⟩)
      cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
    · change 2 ≤ visits P r (row P r b 0) at h₂
      cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  unfold Roster.price fee
  split <;> grind

end LangtonsAnt.OddTransit.Ray
