import NextBand

namespace LangtonsAnt.MidPeriod

/-- Canonical oblique exclusions eliminate every signed oblique drift,
without relying on a reflection of a finite-support board. -/
theorem short_no_oblique_of_certificate
    (oblique : ObliqueExclusionThrough 134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤134)
    (h : HighwayFrom s T P v) : ¬ ThreeOneDrift v := by
  intro hd
  have hbound := h.forty_two_mul_linf hf
  have hl : 126≤P := by unfold ThreeOneDrift at hd; omega
  obtain ⟨w,hw,q,hq⟩ := word_of_three_one hf (by omega) hd h
  exact oblique hP hw q hq

theorem nonstandard_cases_below_136_of_oblique
    (oblique : ObliqueExclusionThrough 134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : HighwayFrom s T P v) (hs : ¬EventuallyStandard s) :
    (DiagonalDrift v ∧ (P=128 ∨ P=132)) ∨
    (ThreeDiagonal v ∧ (P=126 ∨ P=130 ∨ P=134)) := by
  have hm := h.x_clock
  have up : P≤134 := by omega
  have hno := short_no_oblique_of_certificate oblique hf hp up h
  rcases nonstandard_cases_below_148 hf hp (by omega) h hs with ⟨hd,ht⟩|⟨hd|hd,ht⟩
  · exact .inl ⟨hd,by omega⟩
  · exact (hno hd).elim
  · exact .inr ⟨hd,by omega⟩

/-- Exact necessary physical roster through 137 after excluding the
two canonical genuinely oblique directions through 134. -/
theorem translation_roster_below_138_of_oblique
    (oblique : ObliqueExclusionThrough 134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
    (DiagonalDrift v ∧ (P=128 ∨ P=132 ∨ P=136)) ∨
    (ThreeDiagonal v ∧ (P=126 ∨ P=130 ∨ P=134)) := by
  by_cases hs : EventuallyStandard s
  · refine .inl ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hd := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · have hh := nonstandard_cases_below_148 hf hp (by omega) h hs
    rcases hh with ⟨hd,hper⟩|⟨hd|hd,hper⟩
    · exact .inr (.inl ⟨hd,by omega⟩)
    · have hlo : P≤134 := by omega
      exact (short_no_oblique_of_certificate oblique hf hp hlo h hd).elim
    · exact .inr (.inr ⟨hd,by omega⟩)

/-- The certified span threshold is an obstruction to any individual
canonical nonstandard diagonal word below the next standard multiple. -/
theorem canonical_word_requires_wide {P : Nat} {w : Nat→Bool} {k : Int}
    (hc : ConsistentWord P w) (hd : wordDrift P w=(k,-k))
    (hP : P<208) (hne : P≠104) : 14≤layerWidth P w := by
  apply Int.le_of_not_gt
  intro hw
  let s := wordRealization P w
  have hf : FiniteSupport s.board := wordRealization_finite P w
  have hp := hc.period_pos
  have hh : HighwayFrom s 0 P (k,-k) := by
    rw [← hd]
    exact hc.realization_highway hp
  have hstarts : s.dir=.north := by
    have hdir (j : Nat) : (wordTrace (repeatWord P w) (P*j)).2=.north := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Nat.mul_succ]
        exact (congrArg Prod.snd (repeatWord_trace_period hc.1 (P*j))).trans ih
    exact hdir (2*P)
  have hpose (i : Nat) (hi : i≤P) :
      (run s i).pos=addPoint s.pos (wordPos w i) ∧
      (run s i).dir=(wordTrace w i).2 := by
    induction i with
    | zero =>
      refine ⟨?_,hstarts⟩
      rw [run_zero]
      apply Prod.ext <;> simp [wordPos,wordTrace,addPoint]
    | succ j ih =>
      obtain ⟨hpos,hdir⟩ := ih (by omega)
      have hrd : readColor s j=w j := (hc.realization_reads hp j).trans
        (by rw [Nat.mod_eq_of_lt (by omega)])
      have hd' : (run s (j+1)).dir = turn (w j) (wordTrace w j).2 := by
        change turn (readColor s j) (run s j).dir = _
        rw [hrd,hdir]
      refine ⟨?_,hd'⟩
      change move (run s j).pos (run s (j+1)).dir =
        addPoint s.pos (move (wordPos w j) (turn (w j) (wordTrace w j).2))
      rw [hpos,hd']
      generalize hdir' : turn (w j) (wordTrace w j).2 = d
      cases d <;> apply Prod.ext <;> simp [addPoint,move] <;> omega
  let B := botLayer P w + weight s.pos
  have cover (i : Nat) : B≤weight (run s i).pos ∧
      weight (run s i).pos≤B+13 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i<P
      · have hl := botLayer_le_layer (w:=w) hi
        have ht := layer_le_topLayer (w:=w) hi
        change botLayer P w≤weight (wordPos w i) at hl
        change weight (wordPos w i)≤topLayer P w at ht
        rw [(hpose i (by omega)).1]
        simp only [B,weight,addPoint] at hl ht ⊢
        unfold layerWidth at hw
        omega
      · have ht := (hh (i-P) (Nat.zero_le _)).1
        rw [show i-P+P=i by omega] at ht
        obtain ⟨hl,hu⟩ := ih (i-P) (by omega)
        rw [ht]
        simp only [weight] at hl hu ⊢
        omega
  have hs := Twelve.Certified.span_thirteen_standard hf B 0
    (fun i _ => cover i)
  obtain ⟨U,v,hv,hU⟩ := hs
  have hm := hU.1.period_dvd_of_diagonal104 hv hh
  omega

#print axioms short_no_oblique_of_certificate
#print axioms nonstandard_cases_below_136_of_oblique
#print axioms translation_roster_below_138_of_oblique
#print axioms canonical_word_requires_wide

end LangtonsAnt.MidPeriod
