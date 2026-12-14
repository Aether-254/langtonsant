import FlintPorts

/-!
# Six visits opposite either exposed face
-/

namespace LangtonsAnt.OddTransit.Light.OpenEnd
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool} {i : Nat}
variable (A : OpenEnd P r t b) (hk : 2 ≤ (wordDrift P r).1)
include A hk

theorem exterior_black (hi : i<P) (he : atRow r i=outer t b) (hc : r i=true) :
    inDir r i=north b := by
  rcases A.ext_axis he with hd|hd
  · exact hd
  · have := A.enter_white hk ((A.enter_iff hi he).mp hd)
    grind

theorem entering_black :
    ∃ i, i<P ∧ atRow r i=outer t b ∧ inDir r i=north b ∧ r i=true ∧
         lane P r i = lane P r A.lo.down := by
  obtain ⟨h₁,e₁,_,_⟩ := A.enter_port (i:=nextPhase P A.lo.down) (.inl rfl)
  obtain ⟨h₂,e₂,_,_⟩ := A.enter_port (i:=nextPhase P A.lo.wd) (.inr (.inl rfl))
  have hl₁ := down_lane (mem_layerPhases.mp A.lo.down_mem).1 A.lo.down_out
  have hl₂ := down_lane (mem_layerPhases.mp A.lo.wd_mem).1 A.lo.wd_out
  have hl := hl₁.trans ((lane_prior_eq A.lo.wd_pre).trans hl₂.symm)
  have hn : A.lo.down ≠ A.lo.wd := by
    intro e
    have := A.lo.down_black
    rw [e,A.lo.wd_white] at this; contradiction
  obtain ⟨i,hi,ei,li,ci⟩ := black_in_class A.word A.zero h₁ h₂ (e₁.trans e₂.symm) hl
    (next_sep ((mem_layerPhases.mp A.lo.down_mem).1) ((mem_layerPhases.mp A.lo.wd_mem).1) hn)
  exact ⟨i,hi,ei.trans e₁,A.exterior_black hk hi (ei.trans e₁) ci,ci,li.trans hl₁⟩

theorem exiting_black :
    ∃ i, i<P ∧ atRow r i=outer t b ∧ inDir r i=north b ∧ r i=true ∧
         shift P r b (lane P r i) = lane P r A.lo.up := by
  obtain ⟨h₁,e₁,d₁,_⟩ := A.exit_port (i:=prevPhase P A.lo.up) (.inl rfl)
  obtain ⟨h₂,e₂,d₂,_⟩ := A.exit_port (i:=prevPhase P A.lo.wu) (.inr (.inl rfl))
  have hl₁ := shifted h₁ d₁
  have hl₂ := shifted h₂ d₂
  rw [nextPhase_prevPhase (i:=A.lo.up) ((mem_layerPhases.mp A.lo.up_mem).1)] at hl₁
  rw [nextPhase_prevPhase (i:=A.lo.wu) ((mem_layerPhases.mp A.lo.wu_mem).1)] at hl₂
  have hl := shift_inject (hl₁.trans ((lane_prior_eq A.lo.wu_pre).trans hl₂.symm))
  have hn : A.lo.up ≠ A.lo.wu := by
    intro e
    have := A.lo.up_black
    rw [e,A.lo.wu_white] at this; contradiction
  obtain ⟨i,hi,ei,li,ci⟩ := black_in_class A.word A.zero h₁ h₂ (e₁.trans e₂.symm) hl
    (prev_sep ((mem_layerPhases.mp A.lo.up_mem).1) ((mem_layerPhases.mp A.lo.wu_mem).1) hn)
  exact ⟨i,hi,ei.trans e₁,A.exterior_black hk hi (ei.trans e₁) ci,ci,
    (congrArg (shift P r b) li).trans hl₁⟩

theorem five :
    ∃ l : List Nat, l.length=5 ∧ l.Nodup ∧
      ∀ i ∈ l, i<P ∧ atRow r i=outer t b ∧ inDir r i=north b := by
  obtain ⟨a,ha,ea,da,ca,la⟩ := A.entering_black hk
  obtain ⟨z,hb,eb,db,cb,lb⟩ := A.exiting_black hk
  have nab : a ≠ z := by
    intro h
    rw [← h,la] at lb
    exact A.lo.offset lb.symm
  have east {i : Nat} (h : A.exit i) :
      i<P ∧ atRow r i=outer t b ∧ inDir r i=north b ∧ r i=false :=
    ⟨(A.exit_port h).1,(A.exit_port h).2.1,A.exit_north hk h⟩
  obtain ⟨h₁,e₁,d₁,c₁⟩ := east (i:=prevPhase P A.lo.up) (.inl rfl)
  obtain ⟨h₂,e₂,d₂,c₂⟩ := east (i:=prevPhase P A.lo.wu) (.inr (.inl rfl))
  obtain ⟨h₃,e₃,d₃,c₃⟩ := east (i:=prevPhase P A.lo.wd) (.inr (.inr rfl))
  have n₁ : A.lo.up ≠ A.lo.wu := by
    intro e;have := A.lo.up_black;rw [e,A.lo.wu_white] at this;contradiction
  have n₂ : A.lo.up ≠ A.lo.wd := by
    intro e;have := A.lo.up_black;rw [e,A.lo.wd_white] at this;contradiction
  have n₁₂ := prev_sep ((mem_layerPhases.mp A.lo.up_mem).1) ((mem_layerPhases.mp A.lo.wu_mem).1) n₁
  have n₁₃ := prev_sep ((mem_layerPhases.mp A.lo.up_mem).1) ((mem_layerPhases.mp A.lo.wd_mem).1) n₂
  have n₂₃ := prev_sep ((mem_layerPhases.mp A.lo.wu_mem).1) ((mem_layerPhases.mp A.lo.wd_mem).1) A.lo.sep
  refine ⟨[prevPhase P A.lo.up,prevPhase P A.lo.wu,prevPhase P A.lo.wd,a,z],rfl,?_,?_⟩
  · simp;grind (splits := 18)
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by assumption,by assumption⟩

theorem six_next (hl : botLayer P r < neighbor t (!b)) (hu : neighbor t (!b) < topLayer P r) :
    6 ≤ (layerPhases P r (neighbor t (!b))).length := by
  obtain ⟨l,el,hn,hv⟩ := A.five hk
  let u := l.map (prevPhase P)
  have un : u.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hi hj hd => prev_sep (hv _ hi).1 (hv _ hj).1 hd) hn
  have uv (i : Nat) (hi : i ∈ u) :
      i ∈ layerPhases P r (neighbor t (!b)) ∧ outDir r i=north b := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,he,hd⟩ := hv j hj
    refine ⟨mem_layerPhases.mpr ⟨prevPhase_lt hp,?_⟩,(outDir_prevPhase A.word.1 hp).trans hd⟩
    have hh := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hp
    unfold atRow at he
    rw [hd,he] at hh
    cases b <;> simp [layerDelta,north,outer,neighbor] at hh ⊢ <;> omega
  obtain ⟨i,hi,_,bi⟩ := through A.word A.zero hl hu (!b)
  have nf : i ∉ u := by
    intro e
    cases b <;> simp [beta,(uv i e).2,north] at bi
  have nd := List.nodup_cons.mpr ⟨nf,un⟩
  have sub : i::u ⊆ layerPhases P r (neighbor t (!b)) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact hi
    · exact (uv j h).1
  have q := nd.length_le_of_subset sub
  simpa [u,el] using q

end LangtonsAnt.OddTransit.Light.OpenEnd
