import MirrorColumn

namespace LangtonsAnt.Oblique.Mirror
open WidthTen DiagonalStrip

private theorem enter {X B : Int} {s : State}
    (hw : s.pos.1 < X) (hr : X ≤ (step s).pos.1)
    (hp : B%2 = axisParity s) (hg : Guard X B s) :
    (step s).pos.1 = X ∧ (step s).dir = .east ∧ weight (step s).pos-B+1 ∈ launches := by
  have h := eastEntry_positions (cut := X-1) (s := s) (t := 0)
    ⟨show s.pos.1 ≤ X-1 by omega, show X-1 < (step s).pos.1 by omega⟩
  have hx : (step s).pos.1 = X-1+1 := h.2.1
  have hd : (step s).dir = .east := h.2.2
  have hs : Segment X s 1 := by
    intro j hj
    rw [show j=0 by omega]
    change s.pos.1 ≤ X+11
    omega
  have hb : Bounded B (step s) := hg 1 hs (show X-1 ≤ (step s).pos.1 by omega)
    (show (step s).pos.1 ≤ X+11 by omega)
  refine ⟨by omega,hd,?_⟩
  have he := hp.trans (axisParity_step s).symm
  unfold axisParity at he
  rw [hd] at he
  change B%2 = (weight (step s).pos + 1)%2 at he
  unfold Bounded at hb
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Located.progress {D : Row → Prop} {X B : Int} {s : State}
    (h : Located D X B s) (hr : Table D) (hp : B%2 = axisParity s)
    (hg : Guard X B s) (hu : ¬Stable B s) :
    ∃ j, 0 < j ∧ Segment X s j ∧ Located D X B (run s j) := by
  obtain ⟨r,a,hr',ha,hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := keep_column hc (by omega)
    have hz' : Tape (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,?_,r,a,hr',ha,hc',hz',Or.inl ⟨hA,?_⟩⟩
    · intro j hj
      rw [show j = 0 by omega]
      change s.pos.1 ≤ X+11
      omega
    · by_cases hw' : (step s).pos.1 < X
      · exact Or.inl hw'
      · exact Or.inr (enter hw (by omega : X ≤ (step s).pos.1) hp hg)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.inwards r hr'
    simp only [left, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [show weight s.pos-B+1-1 = weight s.pos-B by omega,← hd] at ht
    exact ⟨2,by decide,column_pair (s := s) hr' hA ha hc hz hx (by rw [hd];rfl) hg ht⟩
  · let y := weight s.pos-B+1
    have hy := Lanes.east_mem hA
    obtain ⟨k,t,ht,hcheck⟩ := hr.outwards r hr' _ hy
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
    obtain ⟨z,u,he,hret⟩ := replay_sound hg hu hc ht₀ (by decide) hn
    rw [he] at hcheck
    simp only [Bool.and_eq_true,beq_iff_eq] at hcheck
    obtain ⟨heq,hpass⟩ := hcheck
    subst z
    obtain ⟨j,hs,hx',hd',hy',hc',hz'⟩ := hret
    rw [← hd',← hy'] at hpass
    obtain ⟨hs',hr''⟩ := column_pair (s := run s j) ht hA ha hc' hz' hx'
      (by rw [hd'];rfl) (hg.run_from hs) hpass
    exact ⟨j+2,by omega,hs.append hs',by rw [run_add]; exact hr''⟩

/-- If no seed occurs all traversed parts of the window are accounted for.
The bound holds at every time, not just at returns to the first column. -/
theorem Located.bound {D : Row → Prop} {X B : Int} {s : State}
    (h : Located D X B s) (hr : Table D) (hp : B%2 = axisParity s)
    (hg : Guard X B s) (hu : ¬Stable B s) (j : Nat) : (run s j).pos.1 ≤ X+11 := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    obtain ⟨n,hn,hs,hl⟩ := h.progress hr hp hg hu
    by_cases hlt : j < n
    · exact hs _ hlt
    rw [show j = n+(j-n) by omega,run_add]
    exact ih _ (by omega) hl (hp.trans (axisParity_run s n).symm)
      (hg.run_from hs) (mt (Stable.earlier n) hu)

/-- A single passage through a virgin black window forces a permanent
strip. Only the height constraint is local; freshness concerns the whole
untouched half-plane. No global finite-support premise is imposed. -/
theorem Table.stable {D : Row → Prop} {X B : Int} {s : State}
    (hr : Table D) (hw : s.pos.1 < X)
    (hf : ∀ p : Point, X ≤ p.1 → s.board p = true)
    (hp : B%2 = axisParity s) (hg : Guard X B s)
    (he : ∃ j, X+11 < (run s j).pos.1) : Stable B s := by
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
  obtain ⟨j,hj⟩ := he
  exact Int.not_le_of_gt hj (h.bound hr hp hg hu j)

#print axioms Table.stable
end LangtonsAnt.Oblique.Mirror
