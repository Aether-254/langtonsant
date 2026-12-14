import FlintSkin

/-!
# The exterior port equations in either local compass
-/

namespace LangtonsAnt.OddTransit.Light.OpenEnd
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool} {i j : Nat}
variable (A : OpenEnd P r t b) (hk : 2 ≤ (wordDrift P r).1)

def enter (i : Nat) := i = nextPhase P A.lo.down ∨ i = nextPhase P A.lo.wd ∨
  i = nextPhase P A.lo.wu
def exit (i : Nat) := i = prevPhase P A.lo.up ∨ i = prevPhase P A.lo.wu ∨
  i = prevPhase P A.lo.wd

theorem enter_iff (hi : i < P) (he : atRow r i = outer t b) :
    inDir r i = south b ↔ A.enter i := by
  constructor
  · intro hd
    have hp := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hi
    rw [hd] at hp
    have hm : prevPhase P i ∈ layerPhases P r t := by
      apply mem_layerPhases.mpr
      refine ⟨prevPhase_lt hi,?_⟩
      unfold atRow at he
      cases b <;> simp [layerDelta,south,outer] at hp he <;> omega
    have ho := (outDir_prevPhase A.word.1 hi).trans hd
    rcases A.lo.cover _ hm with h|h|h|h
    · rw [h,A.lo.up_out] at ho;cases b <;> contradiction
    · exact .inl (by rw [← h,nextPhase_prevPhase hi])
    · exact .inr (.inr (by rw [← h,nextPhase_prevPhase hi]))
    · exact .inr (.inl (by rw [← h,nextPhase_prevPhase hi]))
  · rintro (rfl|rfl|rfl)
    · exact (inDir_nextPhase A.word.1 ((mem_layerPhases.mp A.lo.down_mem).1)).trans A.lo.down_out
    · exact (inDir_nextPhase A.word.1 ((mem_layerPhases.mp A.lo.wd_mem).1)).trans A.lo.wd_out
    · exact (inDir_nextPhase A.word.1 ((mem_layerPhases.mp A.lo.wu_mem).1)).trans A.lo.wu_out

theorem exit_iff (hi : i < P) (he : atRow r i = outer t b) :
    outDir r i = east b ↔ A.exit i := by
  constructor
  · intro hd
    have hp := layer_wordPos_nextPhase_of_layer_zero A.zero hi
    rw [hd] at hp
    have hm : nextPhase P i ∈ layerPhases P r t := by
      apply mem_layerPhases.mpr
      refine ⟨nextPhase_lt A.word.period_pos,?_⟩
      unfold atRow at he
      cases b <;> simp [layerDelta,east,outer] at hp he <;> omega
    have ho := (inDir_nextPhase A.word.1 hi).trans hd
    rcases A.lo.cover _ hm with h|h|h|h
    · exact .inl (by rw [← h,prevPhase_nextPhase hi])
    · rw [h,A.lo.down_in] at ho;cases b <;> contradiction
    · exact .inr (.inl (by rw [← h,prevPhase_nextPhase hi]))
    · exact .inr (.inr (by rw [← h,prevPhase_nextPhase hi]))
  · rintro (rfl|rfl|rfl)
    · exact (outDir_prevPhase A.word.1 ((mem_layerPhases.mp A.lo.up_mem).1)).trans A.lo.up_in
    · exact (outDir_prevPhase A.word.1 ((mem_layerPhases.mp A.lo.wu_mem).1)).trans A.lo.wu_in
    · exact (outDir_prevPhase A.word.1 ((mem_layerPhases.mp A.lo.wd_mem).1)).trans A.lo.wd_in

theorem enter_port (h : A.enter i) : i < P ∧ atRow r i = outer t b ∧ inDir r i = south b ∧
    ((i = nextPhase P A.lo.wu ∧ lane P r i = lane P r A.lo.up) ∨
      lane P r i = lane P r A.lo.down) := by
  have step (j : Nat) (hm : j ∈ layerPhases P r t) (ho : outDir r j = south b) :
      nextPhase P j < P ∧ atRow r (nextPhase P j) = outer t b ∧
      inDir r (nextPhase P j) = south b ∧ lane P r (nextPhase P j) = lane P r j := by
    obtain ⟨hj,hj'⟩ := mem_layerPhases.mp hm
    refine ⟨nextPhase_lt A.word.period_pos,?_,(inDir_nextPhase A.word.1 hj).trans ho,
      down_lane hj ho⟩
    unfold atRow
    rw [layer_wordPos_nextPhase_of_layer_zero A.zero hj,hj',ho]
    cases b <;> simp [layerDelta,south,outer] <;> omega
  rcases h with rfl|rfl|rfl
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.down_mem A.lo.down_out
    exact ⟨hp,he,hd,.inr hl⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wd_mem A.lo.wd_out
    exact ⟨hp,he,hd,.inr (hl.trans (lane_prior_eq A.lo.wd_pre).symm)⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wu_mem A.lo.wu_out
    exact ⟨hp,he,hd,.inl ⟨rfl,hl.trans (lane_prior_eq A.lo.wu_pre).symm⟩⟩

theorem exit_port (h : A.exit i) : i < P ∧ atRow r i = outer t b ∧ outDir r i = east b ∧
    ((i = prevPhase P A.lo.wd ∧ shift P r b (lane P r i) = lane P r A.lo.down) ∨
      shift P r b (lane P r i) = lane P r A.lo.up) := by
  have step (j : Nat) (hm : j ∈ layerPhases P r t) (hin : inDir r j = east b) :
      prevPhase P j < P ∧ atRow r (prevPhase P j) = outer t b ∧ outDir r (prevPhase P j) = east b ∧
      shift P r b (lane P r (prevPhase P j)) = lane P r j := by
    obtain ⟨hj,hj'⟩ := mem_layerPhases.mp hm
    have he := (outDir_prevPhase A.word.1 hj).trans hin
    have hl := shifted (prevPhase_lt hj) he
    rw [nextPhase_prevPhase hj] at hl
    refine ⟨prevPhase_lt hj,?_,he,hl⟩
    have hx := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hj
    rw [hin,hj'] at hx
    unfold atRow
    cases b <;> simp [layerDelta,east,outer] at hx ⊢ <;> omega
  rcases h with rfl|rfl|rfl
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.up_mem A.lo.up_in
    exact ⟨hp,he,hd,.inr hl⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wu_mem A.lo.wu_in
    exact ⟨hp,he,hd,.inr (hl.trans (lane_prior_eq A.lo.wu_pre).symm)⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wd_mem A.lo.wd_in
    exact ⟨hp,he,hd,.inl ⟨rfl,hl.trans (lane_prior_eq A.lo.wd_pre).symm⟩⟩

include hk

theorem coincidence (hs : A.enter i) (he : A.exit j) (hl : lane P r i = lane P r j) :
    i = nextPhase P A.lo.wu ∧ j = prevPhase P A.lo.wd := by
  have h₁ := (A.enter_port hs).2.2.2
  have h₂ := (A.exit_port he).2.2.2
  have hn := shift_ne hk b j
  have ho := A.lo.offset
  grind

include A
omit hk in
theorem ext_axis (he : atRow r i = outer t b) :
    inDir r i = north b ∨ inDir r i = south b := by
  have hh : (inDir r i).horizontal ≠ true := by
    intro h
    have hx := (inDir_horizontal_iff _ _).mp h
    have := A.odd
    unfold atRow at he
    cases b <;> simp [outer] at he <;> omega
  cases b <;> cases hd : inDir r i <;> simp [hd,north,south,Direction.horizontal] at hh ⊢

theorem disjoint (hs : A.enter i) (he : A.exit i) : False := by
  obtain ⟨hi,hi',hd,_⟩ := A.enter_port hs
  have ho := (A.exit_port he).2.2.1
  have hb : r i = true := by
    unfold outDir at ho
    rw [hd] at ho
    cases b <;> cases hc : r i <;> simp [hc,east,south,turn,Direction.right] at ho ⊢
  obtain ⟨u,hu,cu,pu⟩ := white_predecessor A.word A.zero (mem_layerPhases.mpr ⟨hi,hi'⟩) hb
  obtain ⟨hp,hp'⟩ := mem_layerPhases.mp hu
  obtain ⟨e₁,e₂⟩ := A.coincidence hk hs he rfl
  have hn : i ≠ u := by intro h; subst u;rw [hb] at cu;contradiction
  rcases A.ext_axis hp' with h|h
  · have hu' := (A.exit_iff hp hp').mp (by unfold outDir;rw [cu,h];cases b <;> rfl)
    exact hn (e₂.trans (A.coincidence hk hs hu' (lane_prior_eq pu)).2.symm)
  · have hu' := (A.enter_iff hp hp').mp h
    exact hn (e₁.trans (A.coincidence hk hu' he (lane_prior_eq pu).symm).1.symm)

theorem enter_white (hs : A.enter i) : r i = false := by
  obtain ⟨hi,he,hd,_⟩ := A.enter_port hs
  cases hc : r i with
  | false => rfl
  | true =>
    exact (A.disjoint hk hs ((A.exit_iff hi he).mp (by unfold outDir;rw [hd,hc];cases b <;> rfl))).elim

theorem exit_north (he : A.exit i) : inDir r i = north b ∧ r i = false := by
  obtain ⟨hi,hl,ho,_⟩ := A.exit_port he
  rcases A.ext_axis hl with h|h
  · refine ⟨h,?_⟩
    unfold outDir at ho
    rw [h] at ho
    cases b <;> cases hc : r i <;> simp [hc,east,north,turn,Direction.left] at ho ⊢
  · exact (A.disjoint hk ((A.enter_iff hi hl).mp h) he).elim

end LangtonsAnt.OddTransit.Light.OpenEnd
