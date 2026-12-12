import ExitPrefix

namespace LangtonsAnt.Oblique.Exit
open WidthTen Mirror DiagonalStrip
variable {N : Nat}

private theorem enter {X B : Int} {s : State}
    (hw : s.pos.1 < X) (hr : X ≤ (step s).pos.1)
    (hp : B%2 = axisParity s) (hg : Prefix s X B N) :
    (step s).pos.1 = X ∧ (step s).dir = .east ∧ weight (step s).pos-B+1 ∈ launches := by
  have h := eastEntry_positions (cut := X-1) (s := s) (t := 0)
    ⟨show s.pos.1 ≤ X-1 by omega, show X-1 < (step s).pos.1 by omega⟩
  have hx : (step s).pos.1 = X-1+1 := h.2.1
  have hd : (step s).dir = .east := h.2.2
  have hb : Bounded B (step s) := hg.before 1 (by have := hg.room (by omega);omega)
    (show X-1 ≤ (step s).pos.1 by omega)
  refine ⟨by omega,hd,?_⟩
  have he := hp.trans (axisParity_step s).symm
  unfold axisParity at he
  rw [hd] at he
  change B%2 = (weight (step s).pos + 1)%2 at he
  unfold Bounded at hb
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem south_step {D : Row → Prop} {k : Nat} (htm : Wall.Timed D k) (hsafe : Wall.Safe true 7 k D) {X B : Int} {s : State}
    (h : Located D X B s) (hr : Table D) (hp : B%2 = axisParity s)
    (hg : Prefix s X B N) (hu : ¬Stable B s) :
    ∃ j, 0 < j ∧ j ≤ N ∧ Located D X B (run s j) := by
  obtain ⟨r,a,hr',ha,hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := keep_column hc (by omega)
    have hz' : Tape (X+1) B (step s).board r.z := hz.west (by omega)
    have := hg.room (by omega)
    refine ⟨1,by decide,by omega,r,a,hr',ha,hc',hz',Or.inl ⟨hA,?_⟩⟩
    · by_cases hw' : (step s).pos.1 < X
      · exact Or.inl hw'
      · exact Or.inr (enter hw (by omega : X ≤ (step s).pos.1) hp hg)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.inwards r hr'
    simp only [left, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [show weight s.pos-B+1-1 = weight s.pos-B by omega,← hd] at ht
    have := hg.room (by omega)
    exact ⟨2,by decide,by omega,(column_pair_short (s := s) hr' hA ha hc hz hx (by rw [hd];rfl) (hg.two hx) ht).2⟩
  · let y := weight s.pos-B+1
    have hy := Lanes.east_mem hA
    obtain ⟨t,ht,hcheck⟩ := htm r hr' _ hy
    have hnz : r.l.east y ≠ 0 := by
      intro he
      change (r.l.east y).testBit a = true at hA
      simp [he] at hA
    rw [right,ite_eq_right hnz] at hcheck
    have hn : replay k r.z 1 y.toNat true ≠ .timeout := by
      intro he
      rw [he] at hcheck
      contradiction
    have ht₀ : Tracks X B s r.z 1 y.toNat true := by
      refine ⟨hz,hx,?_,hd⟩
      dsimp [y]
      simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
      omega
    obtain ⟨z,u,he,hret⟩ := returns hg (hsafe r hr' _ hy hnz) hu hc ht₀ (by decide) hn
    change replay k r.z 1 y.toNat true = .west z u at he
    rw [he] at hcheck
    simp only [Bool.and_eq_true,beq_iff_eq] at hcheck
    obtain ⟨heq,hpass⟩ := hcheck
    subst z
    obtain ⟨j,hs,hx',hd',hy',hc',hz'⟩ := hret
    rw [← hd',← hy'] at hpass
    have h' := hg.after hs
    have := h'.room (by omega)
    obtain ⟨_,hr''⟩ := column_pair_short (s := run s j) ht hA ha hc' hz' hx'
      (by rw [hd'];rfl) (h'.two hx') hpass
    exact ⟨j+2,by omega,by omega,by rw [run_add]; exact hr''⟩

theorem stable {D : Row → Prop} {k : Nat} (htm : Wall.Timed D k) (hsafe : Wall.Safe true 7 k D) {X B : Int} {s : State}
    (hr : Table D) (hw : s.pos.1 < X)
    (hf : ∀ p : Point, X ≤ p.1 → s.board p = true)
    (hp : B%2 = axisParity s) (hg : Prefix s X B N) : Stable B s := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have h : Located D X B s := by
    refine ⟨r,2047,hr',by decide,?_,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    · intro p hx hl hb
      rw [hf p (by omega),show 2047 = 2^11-1 by decide,Nat.testBit_two_pow_sub_one]
      simp [show (weight p-B).toNat < 11 by omega]
    · intro p hx _ _
      dsimp only
      simp [hz,hf p (by omega)]
  have grow (m : Nat) : ∃ i, m ≤ i ∧ i ≤ N ∧ Located D X B (run s i) := by
    induction m with
    | zero => exact ⟨0,by decide,by omega,h⟩
    | succ m ih =>
      obtain ⟨i,hi,hN,hl⟩ := ih
      obtain ⟨j,hj,hjN,hl'⟩ := south_step htm hsafe hl hr
        (hp.trans (axisParity_run s i).symm) (hg.after hN) (mt (Stable.earlier i) hu)
      exact ⟨i+j,by omega,by omega,by rw [run_add]; exact hl'⟩
  obtain ⟨i,hi,hN,_⟩ := grow (N+1)
  omega

end LangtonsAnt.Oblique.Exit
