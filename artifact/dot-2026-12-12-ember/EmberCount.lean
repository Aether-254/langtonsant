import EmberPorts

/-!
# Downstream cost of a thin pair

Two of the entering southbound exterior ports share a lane. Two
of the departing eastbound ports also share a lane, a different one.
Each doubled white lane forces a black read on it. Both black reads
arrive from below, as do the three eastbound ports. These five distinct
arrivals and a through descent force six phases on the next odd row.
-/

namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

theorem prev_sep (hi : i < P) (hj : j < P) (hn : i ≠ j) :
    prevPhase P i ≠ prevPhase P j := by
  intro he
  have := congrArg (nextPhase P) he
  rw [nextPhase_prevPhase hi,nextPhase_prevPhase hj] at this
  exact hn this

theorem next_sep (hi : i < P) (hj : j < P) (hn : i ≠ j) :
    nextPhase P i ≠ nextPhase P j := by
  intro he
  have := congrArg (prevPhase P) he
  rw [prevPhase_nextPhase hi,prevPhase_nextPhase hj] at this
  exact hn this

namespace Band
variable (A : Band P r t) (hk : 2 ≤ (wordDrift P r).1)
include A hk

theorem exterior_black (hi : i<P) (he : atRow r i=t-1) (hc : r i=true) :
    inDir r i=.north := by
  rcases A.ext_axis he with hd|hd
  · exact hd
  · have := A.enter_white hk ((A.enter_iff hk hi he).mp hd)
    grind

theorem entering_black :
    ∃ i, i<P ∧ atRow r i=t-1 ∧ inDir r i=.north ∧ r i=true ∧
         lane P r i = lane P r A.lo.down := by
  obtain ⟨h₁,e₁,_,_⟩ := A.enter_port hk (i:=nextPhase P A.lo.down) (.inl rfl)
  obtain ⟨h₂,e₂,_,_⟩ := A.enter_port hk (i:=nextPhase P A.lo.wd) (.inr (.inl rfl))
  have hl₁ := lane_vertical (i:=A.lo.down) (A.lt .C) (.inr A.down_out)
  have hl₂ := lane_vertical (i:=A.lo.wd) (A.lt .b) (.inr (A.wd_out hk))
  have hl := hl₁.trans ((lane_prior_eq A.lo.wd_pre).trans hl₂.symm)
  have hn : A.lo.down ≠ A.lo.wd := by
    intro e
    have := A.lo.down_black
    rw [e,A.lo.wd_white] at this; contradiction
  obtain ⟨i,hi,ei,li,ci⟩ := black_in_class A.word A.zero h₁ h₂ (e₁.trans e₂.symm) hl
    (next_sep (A.lt .C) (A.lt .b) hn)
  exact ⟨i,hi,ei.trans e₁,A.exterior_black hk hi (ei.trans e₁) ci,ci,li.trans hl₁⟩

theorem exiting_black :
    ∃ i, i<P ∧ atRow r i=t-1 ∧ inDir r i=.north ∧ r i=true ∧
         right P r (lane P r i) = lane P r A.lo.up := by
  obtain ⟨h₁,e₁,d₁,_⟩ := A.exit_port hk (i:=prevPhase P A.lo.up) (.inl rfl)
  obtain ⟨h₂,e₂,d₂,_⟩ := A.exit_port hk (i:=prevPhase P A.lo.wu) (.inr (.inl rfl))
  have hl₁ := lane_east h₁ d₁
  have hl₂ := lane_east h₂ d₂
  rw [nextPhase_prevPhase (i:=A.lo.up) (A.lt .U)] at hl₁
  rw [nextPhase_prevPhase (i:=A.lo.wu) (A.lt .a)] at hl₂
  have hl := right_inject (hl₁.trans ((lane_prior_eq A.lo.wu_pre).trans hl₂.symm))
  have hn : A.lo.up ≠ A.lo.wu := by
    intro e
    have := A.lo.up_black
    rw [e,A.lo.wu_white] at this; contradiction
  obtain ⟨i,hi,ei,li,ci⟩ := black_in_class A.word A.zero h₁ h₂ (e₁.trans e₂.symm) hl
    (prev_sep (A.lt .U) (A.lt .a) hn)
  exact ⟨i,hi,ei.trans e₁,A.exterior_black hk hi (ei.trans e₁) ci,ci,
    (congrArg (right P r) li).trans hl₁⟩

theorem five :
    ∃ l : List Nat, l.length=5 ∧ l.Nodup ∧
      ∀ i ∈ l, i<P ∧ atRow r i=t-1 ∧ inDir r i=.north := by
  obtain ⟨a,ha,ea,da,ca,la⟩ := A.entering_black hk
  obtain ⟨b,hb,eb,db,cb,lb⟩ := A.exiting_black hk
  have nab : a ≠ b := by
    intro h
    rw [← h,la] at lb
    exact A.offset hk lb.symm
  have east {i : Nat} (h : A.exit i) :
      i<P ∧ atRow r i=t-1 ∧ inDir r i=.north ∧ r i=false :=
    ⟨(A.exit_port hk h).1,(A.exit_port hk h).2.1,A.exit_north hk h⟩
  obtain ⟨h₁,e₁,d₁,c₁⟩ := east (i:=prevPhase P A.lo.up) (.inl rfl)
  obtain ⟨h₂,e₂,d₂,c₂⟩ := east (i:=prevPhase P A.lo.wu) (.inr (.inl rfl))
  obtain ⟨h₃,e₃,d₃,c₃⟩ := east (i:=prevPhase P A.lo.wd) (.inr (.inr rfl))
  have n₁ : A.lo.up ≠ A.lo.wu := by
    intro e;have := A.lo.up_black;rw [e,A.lo.wu_white] at this;contradiction
  have n₂ : A.lo.up ≠ A.lo.wd := by
    intro e;have := A.lo.up_black;rw [e,A.lo.wd_white] at this;contradiction
  have n₁₂ := prev_sep (A.lt .U) (A.lt .a) n₁
  have n₁₃ := prev_sep (A.lt .U) (A.lt .b) n₂
  have n₂₃ := prev_sep (A.lt .a) (A.lt .b) A.lo.sep
  refine ⟨[prevPhase P A.lo.up,prevPhase P A.lo.wu,prevPhase P A.lo.wd,a,b],rfl,?_,?_⟩
  · simp only [phase] at n₁₂ n₁₃ n₂₃
    simp;grind (splits := 18)
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by assumption,by assumption⟩

theorem six_next (hl : botLayer P r < t-2) (hu : t-2 < topLayer P r) :
    6 ≤ (layerPhases P r (t-2)).length := by
  obtain ⟨l,el,hn,hv⟩ := A.five hk
  let u := l.map (prevPhase P)
  have un : u.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hi hj hd => prev_sep (hv _ hi).1 (hv _ hj).1 hd) hn
  have uv (i : Nat) (hi : i ∈ u) :
      i ∈ layerPhases P r (t-2) ∧ outDir r i=.north := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,he,hd⟩ := hv j hj
    refine ⟨mem_layerPhases.mpr ⟨prevPhase_lt hp,?_⟩,(outDir_prevPhase A.word.1 hp).trans hd⟩
    have hh := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hp
    unfold atRow at he
    rw [hd,he] at hh
    simp [layerDelta] at hh
    omega
  obtain ⟨i,hi,_,bi⟩ := through A.word A.zero hl hu false
  have nf : i ∉ u := by
    intro e
    simp [beta,(uv i e).2] at bi
  have nd := List.nodup_cons.mpr ⟨nf,un⟩
  have sub : i::u ⊆ layerPhases P r (t-2) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact hi
    · exact (uv j h).1
  have q := nd.length_le_of_subset sub
  simpa [u,el] using q

end Band

/-- Every adjacent pair of four-hit interior odd levels has an
interior lower neighbor of at least six hits, if the neighbor exists. -/
theorem six_four_four (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2)
    (hu : t+2 < topLayer P r) (ho : t%2=1)
    (ha : (layerPhases P r t).length ≤ 4)
    (hb : (layerPhases P r (t+2)).length ≤ 4) :
    6 ≤ (layerPhases P r (t-2)).length := by
  obtain ⟨lo⟩ := extract h hz (by omega) (by omega) ho ha
  obtain ⟨hi⟩ := extract h hz (t:=t+2) (by omega) hu (by omega) hb
  exact Band.six_next ⟨h,hz,ho,lo,hi⟩ hk hl (by omega)

end LangtonsAnt.OddTransit.Light
