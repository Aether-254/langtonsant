import TwoCellAxial
import AxialEight

namespace LangtonsAnt.TwoCellAxial

private theorem phase_step (w : Nat → Bool) (i : Nat) :
    wordPos w (i+1) = move (wordPos w i) (Drift.outDir w i) := rfl

private theorem north_between (w : Nat → Bool) (y : Int) {a b : Nat}
    (hab : a≤b) (ha : (wordPos w a).2≤y) (hb : y<(wordPos w b).2) :
    ∃ i, a≤i ∧ i<b ∧ (wordPos w i).2=y ∧ Drift.outDir w i=.north := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    cases b with
    | zero =>
      have h : a=0 := by omega
      rw [h] at ha
      omega
    | succ j =>
      have hle : a≤j := by
        apply Nat.le_of_not_gt
        intro hn
        have he : a=j+1 := by omega
        rw [he] at ha
        omega
      by_cases hj : y<(wordPos w j).2
      · obtain ⟨i,ha',hi,hy,hd⟩ := ih j (by omega) hle hj
        exact ⟨i,ha',by omega,hy,hd⟩
      · have happ := phase_step w j
        have hv := congrArg Prod.snd happ
        cases hd : Drift.outDir w j <;> simp only [hd,move] at hv <;> try omega
        exact ⟨j,hle,by omega,by omega,hd⟩

private theorem pos_of_north {P i : Nat} {w : Nat → Bool} {y : Int}
    (hd : wordDrift P w=(2,0)) (hi : i<P)
    (hy : (wordPos w i).2=y) (hn : Drift.outDir w i=.north) :
    0<nCnt P w y := by
  have hp : i%2=1 := by
    by_cases h : i%2=0
    · have hc := outDir_horizontal_of_even w h
      rcases hc with hh | hh <;> rw [hn] at hh <;> contradiction
    · omega
  have hc := (mem_CList hd).2 ⟨hi,hy,hp⟩
  have hc' := (mem_rankList hd drift_two_zero_ne_zero).1 hc
  refine List.length_pos_of_mem (Drift.mem_departures.2 ⟨hi,?_,hn⟩)
  exact (Drift.mem_classPhases.1 hc').2

private theorem sum_map_perm {a b : List Int} (hp : a.Perm b) (f : Int → Nat) :
    (a.map f).sum=(b.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y l => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ hl hr => exact hl.trans hr

private theorem sum_map_subset {a b : List Int} (hnd : a.Nodup) (hsub : a⊆b)
    (f : Int → Nat) : (a.map f).sum≤(b.map f).sum := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    have hx : x∈b := hsub (by simp)
    have hp := List.perm_cons_erase hx
    have heq := sum_map_perm hp f
    obtain ⟨hnot,hxs⟩ := List.nodup_cons.1 hnd
    have hsub' : xs ⊆ b.erase x := by
      intro y hy
      have hy' : y∈b := hsub (List.mem_cons_of_mem _ hy)
      have hyx : y≠x := by
        intro e
        subst y
        exact hnot hy
      have hyperm := hp.mem_iff.1 hy'
      rcases List.mem_cons.1 hyperm with h | h
      · exact (hyx h).elim
      · exact h
    have hle := ih hxs hsub'
    simp only [List.map_cons,List.sum_cons] at heq ⊢
    omega

/-- First five and last three positive cuts of a two-cell axial word
are disjoint and fit within the total period/4 budget. -/
theorem cut_frame {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0)) :
    ∃ l u : Int, u-l≥8 ∧ nCnt P w (l-1)=0 ∧ nCnt P w u=0 ∧
      (∀ y : Int, l≤y → y<u → 0<nCnt P w y) ∧
      ((List.range 5).map (fun j : Nat => nCnt P w (l+j))).sum +
      ((List.range 3).map (fun j : Nat => nCnt P w (u-1-j))).sum ≤ P/4 := by
  have hp := pos_period_of_drift_two_zero hd
  let qs := (List.range P).map (fun j => (wordPos w j).2)
  have hne : qs≠[] := List.ne_nil_of_mem (List.mem_map.mpr ⟨0,List.mem_range.mpr hp,rfl⟩)
  let l := qs.min hne
  let u := qs.max hne
  obtain ⟨a,ha',ha⟩ := List.mem_map.mp (List.min_mem hne)
  obtain ⟨b,hb',hb⟩ := List.mem_map.mp (List.max_mem hne)
  have hap := List.mem_range.mp ha'
  have hbp := List.mem_range.mp hb'
  have hbnd (j : Nat) (hj : j<P) :
      l≤(wordPos w j).2 ∧ (wordPos w j).2≤u := by
    have hm : (wordPos w j).2 ∈ qs := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
    exact ⟨List.min_le_of_mem hm,List.le_max_of_mem hm⟩
  have hreal (j : Nat) (hj : j<P) :
      (run (wordRealization P w) j).pos.2 = (wordPos w j).2 := by
    rw [h.realization_run hp]
    change (wordPos (repeatWord P w) (P*(2*P)+j)).2 = _
    rw [repeatWord_position h.1]
    simp only [addPoint,scalePoint,hd,Int.mul_zero,Int.add_zero,Nat.add_mod,Nat.mul_mod_right,
      Nat.zero_add,Nat.mod_eq_of_lt hj]
    simp only [wordPos,repeatWord_trace w (Nat.le_of_lt hj)]
  obtain ⟨j,k,hj,hk,hspread⟩ :=
    AxialWindow.Eight.horizontal_phase_spread (wordRealization_finite P w) hp
      (show HighwayFrom (wordRealization P w) 0 P (2,0) by rw [←hd]; exact h.realization_highway hp)
  simp only [Nat.zero_add] at hspread
  rw [hreal j hj,hreal k hk] at hspread
  have hlen : u-l≥8 := by have := (hbnd j hj).1; have := (hbnd k hk).2; omega
  have hend : (wordPos w P).2=0 := congrArg Prod.snd hd
  have hstart : (wordPos w 0).2=0 := rfl
  have nz (y : Int) (hl : l≤y) (hu : y<u) : 0 < nCnt P w y := by
    by_cases hy : 0≤y
    · obtain ⟨i,_,hi,he,hn⟩ := north_between w y (a:=0) (b:=b)
        (Nat.zero_le _) (by omega) (by omega)
      exact pos_of_north hd (by omega) he hn
    · obtain ⟨i,_,hi,he,hn⟩ := north_between w y (a:=a) (b:=P)
        (by omega) (by omega) (by omega)
      exact pos_of_north hd hi he hn
  have hzero (y : Int) (hy : y<l ∨ u≤y) : nCnt P w y=0 := by
    unfold nCnt
    suffices Drift.departures (2,0) P w (cRep y) .north = [] by rw [this]; rfl
    apply List.eq_nil_iff_forall_not_mem.2
    intro i him
    obtain ⟨hi,hcl,hn⟩ := Drift.mem_departures.1 him
    have hey := ((sameClass_cRep_iff ..).1 hcl).1
    have hnxt : (wordPos w (i+1)).2=y+1 := by rw [phase_step,hn]; simp [move,hey]
    have hnext : (wordPos w (i+1)).2≤u := by
      by_cases he : i+1=P
      · rw [he,hend,←hstart]
        exact (hbnd 0 hp).2
      · exact (hbnd _ (by omega)).2
    have hprev := (hbnd i hi).1
    omega
  let L : List Int := [l,l+1,l+2,l+3,l+4,u-1,u-2,u-3]
  have hnd : L.Nodup := by
    simp [L] <;> omega
  have hsub : L ⊆ rowList P w := by
    intro y hy
    have hlow : minY P w < l := by have := minY_lt_wordPos (w:=w) hap; exact (by simpa only [ha] using this)
    have hhigh : u < maxY P w := by have := wordPos_lt_maxY (w:=w) hbp; exact (by simpa only [hb] using this)
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact mem_rowList_iff.mpr ⟨by omega,by omega⟩
  have htot := sum_map_subset hnd hsub (nCnt P w)
  rw [sum_nCnt_eq_period_div_four h.1 hd] at htot
  refine ⟨l,u,hlen,hzero _ (.inl (by omega)),hzero _ (.inr (by omega)),nz,?_⟩
  rw [show List.range 5=[0,1,2,3,4] by decide,show List.range 3=[0,1,2] by decide]
  simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_zero,Int.natCast_one,
    Int.add_zero,Int.sub_zero] at htot ⊢
  norm_cast
  rw [show u-1-1=u-2 by omega,show u-1-2=u-3 by omega]
  omega

/-- The first five and last three positive horizontal-cut multiplicities
are disjoint in any candidate two-cell axial translation of period at
most 104. The bound uses only the certified fresh eight-row obstruction. -/
theorem short_cut_frame {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0)) (hP : P≤104) :
    ∃ l u : Int, u-l≥8 ∧ nCnt P w (l-1)=0 ∧ nCnt P w u=0 ∧
      (∀ y : Int, l≤y → y<u → 0<nCnt P w y) ∧
      ((List.range 5).map (fun j : Nat => nCnt P w (l+j))).sum +
      ((List.range 3).map (fun j : Nat => nCnt P w (u-1-j))).sum ≤ 25 := by
  obtain ⟨l,u,hu,hl,hr,hz,hm⟩ := cut_frame h hd
  have hmod : P%8=4 := (h.twoCellAxial_period_and_growth_mod_eight (by rw [hd]; exact Or.inl ⟨Or.inl rfl,rfl⟩)).1
  have h100 : P≤100 := by omega
  have hdiv : P/4≤25 := Nat.div_le_div_right h100
  exact ⟨l,u,hu,hl,hr,hz,Nat.le_trans hm hdiv⟩

#print axioms cut_frame
#print axioms short_cut_frame

end LangtonsAnt.TwoCellAxial
