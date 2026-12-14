import EmberLane

/-!
# All six designated exterior ports are white

Look at the even row one below the lower member of a thin pair.
There are three incoming south ports and three outgoing east ports.
They could coincide only at one exceptional pair of labels. Such a
coincidence would be black, and its white predecessor would require
a second port in one of the two lists. That is impossible.
-/

namespace LangtonsAnt.OddTransit.Light.Band
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}
variable (A : Band P r t) (hk : 2 ≤ (wordDrift P r).1)

def enter (i : Nat) := i = nextPhase P A.lo.down ∨ i = nextPhase P A.lo.wd ∨
  i = nextPhase P A.lo.wu
def exit (i : Nat) := i = prevPhase P A.lo.up ∨ i = prevPhase P A.lo.wu ∨
  i = prevPhase P A.lo.wd

theorem up_in : inDir r A.lo.up = .east := by
  have ha : alpha r (A.phase .U) = false := A.lo.up_alpha
  have hh := A.horiz .U
  change inDir r (A.phase .U) = .east
  cases hd : inDir r (A.phase .U) <;> simp [alpha,hd,Direction.horizontal] at ha hh ⊢

theorem down_in : inDir r A.lo.down = .west := A.target_dir (x:=.C) A.lo.down_alpha

theorem down_out : outDir r A.lo.down = .south := by
  have ha : beta r (A.phase .C) = false := A.lo.down_beta
  change outDir r (A.phase .C) = .south
  rcases A.out_axis .C with h|h <;> simp [beta,h] at ha ⊢

theorem up_out : outDir r A.lo.up = .north := A.source_dir (x:=.U) A.lo.up_beta

include hk

theorem lower_white {x : Node} (hw : x∈whites) (hl : high x=false) :
    inDir r (A.phase x) = .east ∧ outDir r (A.phase x) = .south := by
  have hn := A.no_return checked hk hw
  have hh := A.horiz x
  have hc := (A.white_iff x).mpr hw
  cases hd : inDir r (A.phase x) <;>
    simp [source,hl,beta,hd,hc,Direction.horizontal,outDir,turn,Direction.right] at hh hn ⊢

theorem wu_in : inDir r A.lo.wu = .east :=
  (A.lower_white hk (x:=.a) (by decide) rfl).1

theorem wd_in : inDir r A.lo.wd = .east :=
  (A.lower_white hk (x:=.b) (by decide) rfl).1

theorem wu_out : outDir r A.lo.wu = .south :=
  (A.lower_white hk (x:=.a) (by decide) rfl).2

theorem wd_out : outDir r A.lo.wd = .south :=
  (A.lower_white hk (x:=.b) (by decide) rfl).2

theorem enter_iff (hi : i < P) (he : atRow r i = t-1) :
    inDir r i = .south ↔ A.enter i := by
  constructor
  · intro hd
    have hp := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hi
    rw [hd] at hp
    have hm : prevPhase P i ∈ layerPhases P r t := by
      apply mem_layerPhases.mpr
      refine ⟨prevPhase_lt hi,?_⟩
      unfold atRow at he
      simp [layerDelta] at hp
      omega
    have ho := (outDir_prevPhase A.word.1 hi).trans hd
    rcases A.lo.cover _ hm with h|h|h|h
    · rw [h,A.up_out] at ho;contradiction
    · exact .inl (by rw [← h,nextPhase_prevPhase hi])
    · exact .inr (.inr (by rw [← h,nextPhase_prevPhase hi]))
    · exact .inr (.inl (by rw [← h,nextPhase_prevPhase hi]))
  · rintro (rfl|rfl|rfl)
    · exact (inDir_nextPhase A.word.1 (A.lt .C)).trans A.down_out
    · exact (inDir_nextPhase A.word.1 (A.lt .b)).trans (A.wd_out hk)
    · exact (inDir_nextPhase A.word.1 (A.lt .a)).trans (A.wu_out hk)

theorem exit_iff (hi : i < P) (he : atRow r i = t-1) :
    outDir r i = .east ↔ A.exit i := by
  constructor
  · intro hd
    have hp := layer_wordPos_nextPhase_of_layer_zero A.zero hi
    rw [hd] at hp
    have hm : nextPhase P i ∈ layerPhases P r t := by
      apply mem_layerPhases.mpr
      refine ⟨nextPhase_lt A.word.period_pos,?_⟩
      unfold atRow at he
      simp [layerDelta] at hp
      omega
    have ho := (inDir_nextPhase A.word.1 hi).trans hd
    rcases A.lo.cover _ hm with h|h|h|h
    · exact .inl (by rw [← h,prevPhase_nextPhase hi])
    · rw [h,A.down_in] at ho;contradiction
    · exact .inr (.inl (by rw [← h,prevPhase_nextPhase hi]))
    · exact .inr (.inr (by rw [← h,prevPhase_nextPhase hi]))
  · rintro (rfl|rfl|rfl)
    · exact (outDir_prevPhase A.word.1 (A.lt .U)).trans A.up_in
    · exact (outDir_prevPhase A.word.1 (A.lt .a)).trans (A.wu_in hk)
    · exact (outDir_prevPhase A.word.1 (A.lt .b)).trans (A.wd_in hk)

theorem enter_port (h : A.enter i) : i < P ∧ atRow r i = t-1 ∧ inDir r i = .south ∧
    ((i = nextPhase P A.lo.wu ∧ lane P r i = lane P r A.lo.up) ∨
      lane P r i = lane P r A.lo.down) := by
  have step (j : Nat) (hm : j ∈ layerPhases P r t) (ho : outDir r j = .south) :
      nextPhase P j < P ∧ atRow r (nextPhase P j) = t-1 ∧
      inDir r (nextPhase P j) = .south ∧ lane P r (nextPhase P j) = lane P r j := by
    obtain ⟨hj,hj'⟩ := mem_layerPhases.mp hm
    refine ⟨nextPhase_lt A.word.period_pos,?_,(inDir_nextPhase A.word.1 hj).trans ho,
      lane_vertical hj (.inr ho)⟩
    unfold atRow
    rw [layer_wordPos_nextPhase_of_layer_zero A.zero hj,hj',ho]
    simp [layerDelta];omega
  rcases h with rfl|rfl|rfl
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.down_mem A.down_out
    exact ⟨hp,he,hd,.inr hl⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wd_mem (A.wd_out hk)
    exact ⟨hp,he,hd,.inr (hl.trans (lane_prior_eq A.lo.wd_pre).symm)⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wu_mem (A.wu_out hk)
    exact ⟨hp,he,hd,.inl ⟨rfl,hl.trans (lane_prior_eq A.lo.wu_pre).symm⟩⟩

theorem exit_port (h : A.exit i) : i < P ∧ atRow r i = t-1 ∧ outDir r i = .east ∧
    ((i = prevPhase P A.lo.wd ∧ right P r (lane P r i) = lane P r A.lo.down) ∨
      right P r (lane P r i) = lane P r A.lo.up) := by
  have step (j : Nat) (hm : j ∈ layerPhases P r t) (hin : inDir r j = .east) :
      prevPhase P j < P ∧ atRow r (prevPhase P j) = t-1 ∧ outDir r (prevPhase P j) = .east ∧
      right P r (lane P r (prevPhase P j)) = lane P r j := by
    obtain ⟨hj,hj'⟩ := mem_layerPhases.mp hm
    have he := (outDir_prevPhase A.word.1 hj).trans hin
    have hl := lane_east (prevPhase_lt hj) he
    rw [nextPhase_prevPhase hj] at hl
    refine ⟨prevPhase_lt hj,?_,he,hl⟩
    have hx := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hj
    rw [hin,hj'] at hx
    unfold atRow
    simp [layerDelta] at hx
    omega
  rcases h with rfl|rfl|rfl
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.up_mem A.up_in
    exact ⟨hp,he,hd,.inr hl⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wu_mem (A.wu_in hk)
    exact ⟨hp,he,hd,.inr (hl.trans (lane_prior_eq A.lo.wu_pre).symm)⟩
  · obtain ⟨hp,he,hd,hl⟩ := step _ A.lo.wd_mem (A.wd_in hk)
    exact ⟨hp,he,hd,.inl ⟨rfl,hl.trans (lane_prior_eq A.lo.wd_pre).symm⟩⟩

theorem coincidence (hs : A.enter i) (he : A.exit j) (hl : lane P r i = lane P r j) :
    i = nextPhase P A.lo.wu ∧ j = prevPhase P A.lo.wd := by
  have h₁ := (A.enter_port hk hs).2.2.2
  have h₂ := (A.exit_port hk he).2.2.2
  have hn := turn_right_ne hk j
  have ho := A.offset hk
  grind

include A
omit hk in
theorem ext_axis (he : atRow r i = t-1) :
    inDir r i = .north ∨ inDir r i = .south := by
  have hh : (inDir r i).horizontal ≠ true := by
    intro h
    have hx := (inDir_horizontal_iff _ _).mp h
    have := A.odd
    unfold atRow at he
    omega
  cases hd : inDir r i <;> simp [hd,Direction.horizontal] at hh ⊢

theorem disjoint (hs : A.enter i) (he : A.exit i) : False := by
  obtain ⟨hi,hi',hd,_⟩ := A.enter_port hk hs
  have ho := (A.exit_port hk he).2.2.1
  have hb : r i = true := by
    unfold outDir at ho
    rw [hd] at ho
    cases hc : r i <;> simp [hc,turn,Direction.right] at ho ⊢
  obtain ⟨u,hu,cu,pu⟩ := white_predecessor A.word A.zero (mem_layerPhases.mpr ⟨hi,hi'⟩) hb
  obtain ⟨hp,hp'⟩ := mem_layerPhases.mp hu
  obtain ⟨e₁,e₂⟩ := A.coincidence hk hs he rfl
  have hn : i ≠ u := by intro h; subst u;rw [hb] at cu;contradiction
  rcases A.ext_axis hp' with h|h
  · have hu' := (A.exit_iff hk hp hp').mp (by unfold outDir;rw [cu,h];rfl)
    exact hn (e₂.trans (A.coincidence hk hs hu' (lane_prior_eq pu)).2.symm)
  · have hu' := (A.enter_iff hk hp hp').mp h
    exact hn (e₁.trans (A.coincidence hk hu' he (lane_prior_eq pu).symm).1.symm)

theorem enter_white (hs : A.enter i) : r i = false := by
  obtain ⟨hi,he,hd,_⟩ := A.enter_port hk hs
  cases hc : r i with
  | false => rfl
  | true =>
    exact (A.disjoint hk hs ((A.exit_iff hk hi he).mp (by unfold outDir;rw [hd,hc];rfl))).elim

theorem exit_north (he : A.exit i) : inDir r i = .north ∧ r i = false := by
  obtain ⟨hi,hl,ho,_⟩ := A.exit_port hk he
  rcases A.ext_axis hl with h|h
  · refine ⟨h,?_⟩
    unfold outDir at ho
    rw [h] at ho
    cases hc : r i <;> simp [hc,turn,Direction.left] at ho ⊢
  · exact (A.disjoint hk ((A.enter_iff hk hi hl).mp h) he).elim

end LangtonsAnt.OddTransit.Light.Band
