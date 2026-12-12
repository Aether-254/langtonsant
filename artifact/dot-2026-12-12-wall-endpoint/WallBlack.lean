import WallWhite

namespace LangtonsAnt.Oblique.Wall
open WidthTen Mirror DiagonalStrip

def Timed (D : Row → Prop) (k : Nat) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, ∃ t, D t ∧ Mirror.right k r t y = true

theorem timed_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w) (hc : ∀ j < (n+w-1)/w, Mirror.checkChunk w n k rows target j = true) :
    Timed (RowAt rows n) k := by
  rintro _ ⟨i,hi,rfl⟩ y hy
  have he := Mirror.extract hw hc hi
  simp only [Mirror.checkRow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at he
  obtain ⟨hj,hr⟩ := he.2 y hy
  exact ⟨rows (target i y),⟨_,hj,rfl⟩,hr⟩

/-- Given the independent wall certificate, neither the intermediate
heights nor the westward return require a global corridor premise. -/
private theorem returns {X B : Int} {s : State} {k a b x h : Nat} {e : Bool}
    (hnw : replay k b x h e ≠ .wall) (hu : ¬Stable B s) (ha : ColMask X B s.board a)
    (ht : Tracks X B s b x h e) (hd : x = 0 → e = false)
    (hc : replay k b x h e ≠ .timeout) :
    ∃ z y, replay k b x h e = .west z y ∧ Returned X B s a z y := by
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    have hs := ht.xpos
    rw [replay.eq_def] at hc hnw ⊢
    dsimp only at hc hnw ⊢
    by_cases hx : 11 < x
    · rw [ite_eq_left hx] at hc
      exact False.elim (hc rfl)
    have hh : ¬outside h = true := by
      intro he
      rw [ite_eq_right hx,ite_eq_left he] at hnw
      exact hnw rfl
    rw [ite_eq_right hx,ite_eq_right hh] at hc hnw ⊢
    by_cases hv : x = 0
    · rw [ite_eq_left (show (x == 0) = true by simp [hv])]
      refine ⟨_,_,rfl,0,fun j hj => by omega,?_,?_,ht.height,ha,ht.tape⟩
      · change s.pos.1 = X
        omega
      · change s.dir = .west
        rw [ht.facing,hd hv]
        rfl
    have hn : ¬hit b x h e = true := by
      intro he
      exact hu ⟨0,(ht.seed (by omega) he).permanent⟩
    rw [ite_eq_right (show ¬(x == 0) = true by simp [hv]),ite_eq_right hn] at hc hnw ⊢
    cases k with
    | zero => exact False.elim (hc rfl)
    | succ k =>
      let m := middle b x h e
      let r := leaves b x h e
      obtain ⟨hp,_,hstep⟩ := ht.pair (by omega) hh
      have hs₂ := segment_two (s := s) (X := X) (by omega) (by omega)
      let next := replay k (writes b x h e) (shift x r) (shift m r) r
      change (if outside m then .wall else next) ≠ .timeout at hc
      change (if outside m then .wall else next) ≠ .wall at hnw
      have hm : ¬outside m = true := by
        intro he
        rw [ite_eq_left he] at hnw
        exact hnw rfl
      change ∃ z y, (if outside m then .wall else next) = .west z y ∧ _
      rw [ite_eq_right hm] at hc hnw ⊢
      have hr : shift x r = 0 → r = false := by cases r <;> simp [shift]
      have ha' : ColMask X B (step s).board a := keep_column ha (by omega)
      have ha'' : ColMask X B (run s 2).board a := keep_column ha' (show (step s).pos.1 ≠ X by omega)
      obtain ⟨z,y,hout,hret⟩ := ih k (by omega) hnw
        (mt (Stable.earlier 2) hu) ha'' (hstep hm) hr hc
      exact ⟨z,y,hout,hret.earlier hs₂⟩


private theorem enter {X B : Int} {s : State}
    (hw : s.pos.1 < X) (hr : X ≤ (step s).pos.1)
    (hp : B%2 = axisParity s) (hg : Guarded X B 7 s) :
    (step s).pos.1 = X ∧ (step s).dir = .east ∧ weight (step s).pos-B+1 ∈ launches := by
  have h := eastEntry_positions (cut := X-1) (s := s) (t := 0)
    ⟨show s.pos.1 ≤ X-1 by omega, show X-1 < (step s).pos.1 by omega⟩
  have hx : (step s).pos.1 = X-1+1 := h.2.1
  have hd : (step s).dir = .east := h.2.2
  have hb : Bounded B (step s) := hg 1 (show X-1 ≤ (step s).pos.1 by omega)
    (show (step s).pos.1 ≤ X+(7:Nat) by omega)
  refine ⟨by omega,hd,?_⟩
  have he := hp.trans (axisParity_step s).symm
  unfold axisParity at he
  rw [hd] at he
  change B%2 = (weight (step s).pos + 1)%2 at he
  unfold Bounded at hb
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem south_step {D : Row → Prop} {k : Nat} (htm : Timed D k) (hsafe : Safe true 7 k D) {X B : Int} {s : State}
    (h : Located D X B s) (hr : Table D) (hp : B%2 = axisParity s)
    (hg : Guarded X B 7 s) (hu : ¬Stable B s) :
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
    exact ⟨2,by decide,column_pair_short (s := s) hr' hA ha hc hz hx (by rw [hd];rfl) (hg.first_two (by decide) hx) ht⟩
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
    have scene : Scene true X B s r.z 1 y.toNat true :=
      ⟨hz,ht₀.xpos,ht₀.height,hd⟩
    have hnw := no_wall hg scene (hsafe r hr' _ hy hnz)
    obtain ⟨z,u,he,hret⟩ := returns hnw hu hc ht₀ (by decide) hn
    rw [he] at hcheck
    simp only [Bool.and_eq_true,beq_iff_eq] at hcheck
    obtain ⟨heq,hpass⟩ := hcheck
    subst z
    obtain ⟨j,hs,hx',hd',hy',hc',hz'⟩ := hret
    rw [← hd',← hy'] at hpass
    obtain ⟨hs',hr''⟩ := column_pair_short (s := run s j) ht hA ha hc' hz' hx'
      (by rw [hd'];rfl) ((hg.after j).first_two (by decide) hx') hpass
    exact ⟨j+2,by omega,hs.append hs',by rw [run_add]; exact hr''⟩

/-- If no seed occurs all traversed parts of the window are accounted for.
The bound holds at every time, not just at returns to the first column. -/
theorem south_bound {D : Row → Prop} {k : Nat} (htm : Timed D k) (hsafe : Safe true 7 k D) {X B : Int} {s : State}
    (h : Located D X B s) (hr : Table D) (hp : B%2 = axisParity s)
    (hg : Guarded X B 7 s) (hu : ¬Stable B s) (j : Nat) : (run s j).pos.1 ≤ X+11 := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    obtain ⟨n,hn,hs,hl⟩ := south_step htm hsafe h hr hp hg hu
    by_cases hlt : j < n
    · exact hs _ hlt
    rw [show j = n+(j-n) by omega,run_add]
    exact ih _ (by omega) hl (hp.trans (axisParity_run s n).symm)
      (hg.after n) (mt (Stable.earlier n) hu)

/-- A single passage through a virgin black window forces a permanent
strip. Only the height constraint is local; freshness concerns the whole
untouched half-plane. No global finite-support premise is imposed. -/
theorem south_stable {D : Row → Prop} {k : Nat} (htm : Timed D k) (hsafe : Safe true 7 k D) {X B : Int} {s : State}
    (hr : Table D) (hw : s.pos.1 < X)
    (hf : ∀ p : Point, X ≤ p.1 → s.board p = true)
    (hp : B%2 = axisParity s) (hg : Guarded X B 7 s)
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
  exact Int.not_le_of_gt hj (south_bound htm hsafe h hr hp hg hu j)


#print axioms south_stable
end LangtonsAnt.Oblique.Wall
