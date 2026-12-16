import RampColumn

namespace LangtonsAnt.Oblique.Ramp
open WidthTen DiagonalStrip

variable {p : Profile} {s : State} {X B : Int} {D : Row → Prop}

private theorem entry {o : Bool} (hw : s.pos.1 < X) (hr : X ≤ (step s).pos.1)
    (hp : (B+1-offset o)%2 = axisParity s) (hg : Wall.Guarded X B 1 s) :
    (step s).pos.1 = X ∧ (step s).dir = .east ∧
    weight (step s).pos-B+offset o ∈ launches := by
  have h := eastEntry_positions (cut := X-1) (s := s) (t := 0)
    ⟨show s.pos.1 ≤ X-1 by omega, show X-1 < (step s).pos.1 by omega⟩
  have hx : (step s).pos.1 = X-1+1 := h.2.1
  have hd : (step s).dir = .east := h.2.2
  have hx' : s.pos.1 = X-1 := h.1
  have hl := (hg 0 (show X-1 ≤ s.pos.1 by omega) (show s.pos.1 ≤ X+(1:Nat) by omega)).1
  have hu := (hg 1 (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+(1:Nat) by omega)).2
  refine ⟨by omega,hd,?_⟩
  have he := hp.trans (axisParity_step s).symm
  unfold axisParity at he
  rw [hd] at he
  change (B+1-offset o)%2 = (weight (step s).pos + 1)%2 at he
  have hv : weight (step s).pos = weight s.pos+1 := by
    change weight (move s.pos (step s).dir) = _
    rw [Mirror.move_weight,hd]
    rfl
  change B ≤ weight s.pos at hl
  change weight (step s).pos ≤ B+10 at hu
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  cases o <;> simp only [offset,ite_true,Bool.false_eq_true,ite_false] at he ⊢ <;> omega

theorem Located.progress (h : Located p.dark D X B s) (hr : Table p D)
    (hp : (B+1-offset p.dark)%2 = axisParity s) (hg : Guard p X B s) (hu : ¬Stable B s) :
    ∃ j, 0 < j ∧ Located p.dark D X B (run s j) := by
  obtain ⟨r,a,hr',ha,hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := Mirror.keep_column hc (by omega)
    have hz' : Tape p.dark (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,r,a,hr',ha,hc',hz',Or.inl ⟨hA,?_⟩⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    · exact Or.inr (entry hw (by omega : X ≤ (step s).pos.1) hp hg.inner)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.inwards r hr'
    simp only [left,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [Int.add_sub_cancel,←hd] at ht
    exact ⟨2,by decide,column_pair (s := s) hr' hA ha hc hz hx (by rw [hd];rfl) hg.inner ht⟩
  · let y := weight s.pos-B+offset p.dark
    have hy := Lanes.east_mem hA
    obtain ⟨k,t,ht,hcheck⟩ := hr.outwards r hr' _ hy
    have hnz : r.l.east y ≠ 0 := by
      intro he
      change (r.l.east y).testBit a = true at hA
      simp [he] at hA
    rw [right,ite_eq_right hnz] at hcheck
    have hn : replay p k r.z 1 (Wall.start p.dark y.toNat) true ≠ .timeout := by
      intro he
      rw [he] at hcheck
      contradiction
    have ht₀ : Tracks p.dark X B s r.z 1 (Wall.start p.dark y.toNat) true := by
      refine ⟨hz,hx,?_,hd⟩
      simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
      cases he : p.dark <;> simp [y,he,offset,Wall.start] at hy ⊢ <;> omega
    obtain ⟨z,u,he,hret⟩ := replay_sound hg hu hc ht₀ (by decide) hn
    rw [he] at hcheck
    simp only [Bool.and_eq_true,beq_iff_eq] at hcheck
    obtain ⟨heq,hpass⟩ := hcheck
    subst z
    obtain ⟨j,hx',hd',hy',hc',hz'⟩ := hret
    rw [←hd',←hy'] at hpass
    refine ⟨j+2,by omega,?_⟩
    rw [run_add]
    exact column_pair (s := run s j) ht hA ha hc' hz' hx' (by rw [hd'];rfl)
      (hg.after j).inner hpass

theorem Located.bound {o : Bool} (h : Located o D X B s) : s.pos.1 ≤ X+1 := by
  obtain ⟨_,_,_,_,_,_,⟨_,h|⟨h,_,_⟩⟩|⟨h,_,_⟩⟩ := h <;> omega

/-- Absence of a seed gives arbitrarily late renewals at or west of X+1.
No longitudinal bound is imposed on the intermediate parts of an excursion. -/
theorem Table.stable (hr : Table p D) (hw : s.pos.1 < X)
    (hf : ∀ q : Point, X ≤ q.1 → s.board q = p.dark)
    (hp : (B+1-offset p.dark)%2 = axisParity s) (hg : Guard p X B s)
    (he : EscapesEast s) : Stable B s := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hi : Located p.dark D X B s := by
    refine ⟨r,initial p.dark,hr',by cases p.dark <;> decide,?_,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    · intro q hx hl hb
      rw [hf q (by omega)]
      cases p.dark
      · simp [initial]
      · rw [show initial true = 2^11-1 by decide,Nat.testBit_two_pow_sub_one]
        simp [show (weight q-B).toNat < 11 by omega]
    · intro q hx _ _
      rw [hf q (by omega),hz]
      cases p.dark <;> simp [Wall.ink]
  have late (N : Nat) : ∃ j, N ≤ j ∧ Located p.dark D X B (run s j) := by
    induction N with
    | zero => exact ⟨0,by decide,hi⟩
    | succ n ih =>
      obtain ⟨i,hi',h⟩ := ih
      obtain ⟨j,hj,hh⟩ := h.progress hr (hp.trans (axisParity_run s i).symm)
        (hg.after i) (mt (Stable.earlier i) hu)
      exact ⟨i+j,by omega,by rwa [run_add]⟩
  obtain ⟨T,hT⟩ := he (X+1)
  obtain ⟨j,hj,hrow⟩ := late T
  exact Int.not_le_of_gt (hT j hj) hrow.bound

#print axioms Located.progress
#print axioms Table.stable
end LangtonsAnt.Oblique.Ramp
