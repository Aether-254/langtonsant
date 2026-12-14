import DiagonalPressure

namespace LangtonsAnt.DiagonalLedger
variable {s : State} {X B : Int} {r n t : Nat}

def Locked (q : State) (X B : Int) (r : Nat) : Prop :=
  ink q (port (X-1) B 0)=1 ∧ ink q (port (X-1) B r)=1 ∧
  ink q (porch X B 1)=0 ∧ ink q (porch X B r)=0

/-- The western neighbouring rims are both marked and both outer porches
are white. The checkpoint excludes the three terminal sites at which some
of the counted passages need not yet have been processed. -/
theorem Passage.locked (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (hr : 2≤r)
    (h₀ : (run s n).pos≠port (X-1) B 0)
    (h₁ : (run s n).pos≠porch X B 1) (h₂ : (run s n).pos≠porch X B r)
    (hf : Full (run s n) X B r) : Locked (run s n) X B r := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨lo,lo',_⟩ := w.floor_pressure hs h₁ h₀
    obtain ⟨hi,hi'⟩ := w.ceiling_pressure hs h₂
    rw [hf.2.2.1 2 (by decide) hr,hf.2.2.2 1 (by decide) hr] at lo
    rw [hf.2.2.1 r (by omega) (by omega),hf.2.2.2 r (by omega) (by omega)] at hi
    have hb := ink_le (run s n) (port (X-1) B 0)
    have ht := ink_le (run s n) (port (X-1) B (r+1))
    unfold Locked
    omega

/-- A maximal paired record retains the lock on the neighbouring pair.
No assumption about the initial board at the lower western rim is needed. -/
theorem Advance.maximal_locked (w : Advance s X B r n)
    (hs : level s.pos<2*X-B-2) (hr : 0<r)
    (he : tally s (layer (2*X-B)) n=3*r-1) : Locked (run s n) X B r := by
  obtain ⟨u,k,hn,wf,hf,hk,hk',hp,ha,_,ho,_⟩ := w.maximal hr hs he
  have h₀ (j : Nat) : (run s u).pos≠port (X-1) B j := by
    intro e
    have h := porch_level X B k
    rw [←hp,e,port_level] at h
    omega
  have h₁ (j : Nat) (hj : j≠k) : (run s u).pos≠porch X B j := by
    intro e
    have h := porch_weight X B k
    rw [←hp,e,porch_weight] at h
    omega
  have same (p : Point) (hl : level p<2*X-B) (hn' : (run s u).pos≠p) :
      ink (run s n) p=ink (run s u) p := by
    have hx : p≠(run s (u+1)).pos := by intro e;rw [e,ha,port_level] at hl;omega
    have hy : p≠(run s (u+2)).pos := by intro e;rw [e,ho,throat_level] at hl;omega
    have hb : (run s n).board p=(run s u).board p := by
      rw [hn]
      change flip (run s (u+2)).board (run s (u+2)).pos p=_
      rw [flip_other _ hy]
      change flip (run s (u+1)).board (run s (u+1)).pos p=_
      rw [flip_other _ hx]
      change flip (run s u).board (run s u).pos p=_
      rw [flip_other _ (Ne.symm hn')]
    simp only [ink,hb]
  have hm := wf.locked hs (by omega) (h₀ 0) (h₁ 1 (by omega)) (h₁ r (by omega)) hf
  unfold Locked
  rw [same _ (by rw [port_level];omega) (h₀ 0), same _ (by rw [port_level];omega) (h₀ r),
      same _ (by rw [porch_level];omega) (h₁ 1 (by omega)),
      same _ (by rw [porch_level];omega) (h₁ r (by omega))]
  exact hm

/-- A record launch at the roof is impossible at *any* traffic count. -/
private theorem Advance.no_roof (w : Advance s X B r n)
    (h : (run s n).pos=port (X+1) B r) (hd : (run s n).dir=.east) : False := by
  obtain ⟨u,hu,wf,after,_⟩ := w.last
  obtain ⟨k,_,_,hp,ha,_,hc,ho,_⟩ := w.launch hu wf after
  have ne : s.pos≠port (X+1) B r := by
    intro e;have := w.start;rw [e,port_level] at this;omega
  obtain ⟨v,hv,hv'⟩ := pred_at ne h hd
  have hvo : (run s v).pos=throat X B r := by
    rw [hv'];apply Prod.ext <;> simp [back,port,throat,move] <;> omega
  have hvs : (run s v).dir=.south := by
    have hx := w.aligned.trans (axisParity_run s v).symm
    unfold axisParity at hx
    rw [hvo,throat_weight] at hx
    have hn : (run s v).dir≠.north := by
      intro e
      have hs' : s.pos≠throat X B r := by intro he;have := w.start;rw [he,throat_level] at this;omega
      obtain ⟨j,hj,hj'⟩ := pred_at hs' hvo e
      have hh := w.prior j (by omega)
      simp only [hj',back,level,port,throat,move] at hh
      omega
    cases hvd : (run s v).dir <;> rw [hvd] at hx hn <;>
      simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte,reduceCtorEq] at hx hn ⊢ <;>
      first | contradiction | trivial | omega
  have hs' : s.pos≠throat X B r := by intro he;have := w.start;rw [he,throat_level] at this;omega
  obtain ⟨j,hj,hj'⟩ := pred_at hs' hvo hvs
  have hja : (run s j).pos=port X B r := by rw [hj'];simp [back,throat,move]
  have hje : (run s j).dir=.east := by
    have hh := wf.pair.horizontal (port_level X B r) j hja
    have hn : (run s j).dir≠.west := by
      intro e
      have hn' : s.pos≠port X B r := by intro h;have := w.start;rw [h,port_level] at this;omega
      obtain ⟨a,he,he'⟩ := pred_at hn' hja e
      have h' := (w.band a (by omega)).2
      simp only [he',back,port,move,weight] at h'
      omega
    cases hd' : (run s j).dir <;> simp [hd',Direction.horizontal] at hh hn ⊢
  have hj₀ : j=u+1 := by
    have hj₁ : u<j := by
      have hn : u≠j := by
        intro e
        have h' := wf.pair.stop
        rw [e,hja,port_level] at h'
        omega
      omega
    have hx : s.pos≠port X B r := by intro e;have := w.start;rw [e,port_level] at this;omega
    obtain ⟨a,he,he'⟩ := pred_at hx hja hje
    have hn : a≤u := by
      apply Nat.le_of_not_gt;intro h'
      have h'' := after a h' (by omega)
      change (run s a).pos=porch X B r at he'
      rw [he',porch_level] at h''
      omega
    omega
  have hk : k=r := by
    have hx := port_weight X B k
    rw [←ha,←hj₀,hja,port_weight] at hx
    omega
  subst k
  have he : (run s u).board (throat X B r)=false := by
    have h' := wf.upper.2
    cases ht : (run s u).board (throat X B r) <;> simp [ink,hc,ht] at h' ⊢
  have h₁ : throat X B r≠(run s u).pos := by
    intro e;have := wf.pair.stop;rw [←e,throat_level] at this;omega
  have h₂ : throat X B r≠(run s j).pos := by
    intro e;have := throat_level X B r;rw [e,hja,port_level] at this;omega
  have h₃ : (run s v).board (throat X B r)=false := by
    rw [hj]
    change flip (run s j).board (run s j).pos _=_
    rw [flip_other _ h₂,hj₀]
    change flip (run s u).board (run s u).pos _=_
    rw [flip_other _ h₁,he]
  rw [hv] at hd
  change (step (run s v)).dir=.east at hd
  simp [step,hvo,hvs,h₃,turn,Direction.right] at hd

theorem Advance.interior (w : Advance s X B r n) :
    ∃ k, 1≤k ∧ k<r ∧ (run s n).pos=port (X+1) B k ∧ (run s n).dir=.east := by
  have hh := w.record
  have hd : (run s n).dir=.east := by
    have hx := w.aligned.trans (axisParity_run s n).symm
    unfold axisParity at hx
    cases n with
    | zero => have := w.start;rw [run_zero] at hh;omega
    | succ n =>
      have h' := w.prior n (by omega)
      have mv : (run s (n+1)).pos=move (run s n).pos (run s (n+1)).dir := rfl
      rw [mv] at hh hx
      cases hd : (run s (n+1)).dir <;> rw [hd] at hh hx <;>
        simp only [Direction.horizontal,move,level,weight,Bool.false_eq_true,↓reduceIte] at hx hh h' <;>
        first | rfl | omega
  have lo : B<weight (run s n).pos := by
    cases n with
    | zero => have := w.start;rw [run_zero] at hh;omega
    | succ n =>
      have h' := (w.band n (by omega)).1
      change B<weight (move (run s n).pos (run s (n+1)).dir)
      rw [hd];simp only [weight,move] at h' ⊢;omega
  let k := ((run s n).pos.1-X-1).toNat
  have hi := (w.band n (Nat.le_refl _)).2
  have h : 1≤k ∧ k≤r ∧ (run s n).pos=port (X+1) B k := by
    simp only [Prod.ext_iff,level,weight,k,port] at hh hi lo ⊢;omega
  have hn : k≠r := by intro e;exact w.no_roof (e ▸ h.2.2) hd
  exact ⟨k,h.1,by omega,h.2.2,hd⟩

#print axioms Passage.locked
#print axioms Advance.maximal_locked
#print axioms Advance.interior
end LangtonsAnt.DiagonalLedger
