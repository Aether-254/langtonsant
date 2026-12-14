import DiagonalOrigins

namespace LangtonsAnt.DiagonalLedger
variable {s : State} {X B : Int} {r n t : Nat}

/-- A south read at the outer diagonal was launched at a white east port. -/
theorem Passage.birth (w : Passage s X B r n) (k : Nat) (ht : t<n)
    (h : (run s t).pos=throat X B k) :
    ∃ i, t=i+1 ∧ (run s i).pos=port X B k ∧ (run s i).dir=.east ∧
      (run s i).board (port X B k)=false := by
  have hs : s.pos≠throat X B k := by
    intro e;have := w.pair.start;rw [e,throat_level] at this;omega
  have hd := (w.pair.front (throat_level X B k) ht h).1
  obtain ⟨i,hi,hp⟩ := pred_at hs h hd
  have hp' : (run s i).pos=port X B k := by simpa [back,throat,move] using hp
  subst t
  refine ⟨i,rfl,hp',?_⟩
  have hH := w.pair.horizontal (port_level X B k) i hp'
  have hN := (w.pair.port (port_level X B k)
    (w.clear _ (by simp [port];omega)) (w.clear _ (by simp [port,move];omega))
    (w.clear _ (by simp [port,move];omega))).2 i (by omega) hp'
  change (step (run s i)).dir=.south at hd
  cases hx : (run s i).dir <;> cases hb : (run s i).board (port X B k) <;>
    simp [step,hp',hx,hb,turn,Direction.horizontal,Direction.right,Direction.left] at hd hH hN ⊢

/-- The north return at the lowest porch is always the three-step excursion
through its adjacent east port, southern throat and floor, in that order. -/
theorem Passage.low_return (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (ht : t≤n) (h : (run s t).pos=porch X B 1)
    (hd : (run s t).dir=.north) :
    (run s t).board (port X B 1)=true ∧
    ∃ i, t=i+4 ∧ (run s i).pos=porch X B 1 ∧ (run s (i+1)).dir=.east := by
  have ne (k : Nat) : s.pos≠port X B k := by
    intro e;rw [e,port_level] at hs;omega
  have np : s.pos≠porch X B 1 := by
    intro e;rw [e,porch_level] at hs;omega
  obtain ⟨j,hj,hj'⟩ := pred_at np h hd
  have ha : (run s j).pos=port X B 0 := by
    rw [hj'];apply Prod.ext <;> simp [back,porch,move,port] <;> omega
  have hw : (run s j).dir=.west := by
    have hh := w.pair.horizontal (port_level X B 0) j ha
    have hk := tally_zero w.zero (show j<n by omega)
    cases h' : (run s j).dir <;>
      simp [incoming,ha,h',Direction.horizontal] at hh hk ⊢
  obtain ⟨a,ha',ha''⟩ := pred_at (ne 0) ha hw
  have ho : (run s a).pos=throat X B 1 := by
    rw [ha''];exact (next_throat X B 0).symm
  obtain ⟨b,hb,hb',hb'',color⟩ := w.birth 1 (by omega) ho
  obtain ⟨i,hi,hi'⟩ := pred_at (ne 1) hb' hb''
  refine ⟨?_,i,by omega,hi',by rw [←hi];exact hb''⟩
  have hn : port X B 1≠(run s j).pos := by
    rw [ha];simp [port,Prod.ext_iff];omega
  have hn' : port X B 1≠(run s a).pos := by
    rw [ho];simp [throat,move,Prod.ext_iff];omega
  rw [hj]
  change flip (run s j).board (run s j).pos _=_
  rw [flip_other _ hn,ha']
  change flip (run s a).board (run s a).pos _=_
  rw [flip_other _ hn',hb]
  change flip (run s b).board (run s b).pos _=_
  rw [hb',flip_same,color]
  rfl

private theorem Passage.porch_count (w : Passage s X B r n)
    (k : Nat) :
    tally s (atSite (porch X B k)) n =
      tally s (outgoing (porch X B k) .east) n + tally s (outgoing (porch X B k) .west) n := by
  have h : tally s (atSite (porch X B k)) n =
      tally s (fun q => outgoing (porch X B k) .east q + outgoing (porch X B k) .west q) n := by
    apply tally_congr;intro i _
    by_cases he : (run s i).pos=porch X B k
    · rcases w.vertical k he with hd|hd <;> cases hb : (run s i).board (porch X B k) <;>
        simp [atSite,outgoing,step,he,hd,hb,turn,Direction.right,Direction.left]
    simp [atSite,outgoing,he]
  rw [h]
  generalize (outgoing (porch X B k) .east)=f
  generalize (outgoing (porch X B k) .west)=g
  clear w h
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,tally,tally,ih];omega

theorem Passage.porch_east (w : Passage s X B r n) (k : Nat) :
    tally s (outgoing (porch X B k) .east) n = tally s (incoming (port X B k) .east) n := by
  have h := outgoing_count s n (porch X B k) .east
  have hl : (run s n).pos≠port X B k := by
    intro e;have := w.pair.stop;rw [e,port_level] at this;omega
  have hi : s.pos≠port X B k := by
    intro e;have := w.pair.start;rw [e,port_level] at this;omega
  rw [show move (porch X B k) .east=port X B k by simp [porch,move],
    show incoming (port X B k) .east s=0 by simp [incoming,hi],
    show incoming (port X B k) .east (run s n)=0 by simp [incoming,hl],
    Nat.add_zero,Nat.add_zero] at h
  exact h

/-- Before a final east launch, three earlier east departures at height two
would force exactly one earlier west departure there, leaving the porch white.
The only east turn from white is a north return, which made the port black. -/
theorem Passage.low_lock (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (h : (run s n).pos=porch X B 1)
    (he : tally s (incoming (port X B 1) .east) n=3)
    (hd : (run s (n+1)).dir=.east) : (run s n).board (port X B 1)=true := by
  let p := porch X B 1
  have hw := w.porch_count 1
  rw [w.porch_east,he] at hw
  have hc : s.board p=false := by apply w.clear;simp [p,porch,move,port]
  have low : 0<tally s (outgoing p .west) n := by
    obtain ⟨i,hi,ha,hz⟩ := tally_appears
      (show 0<tally s (atSite p) n by unfold p;omega)
    have hp : (run s i).pos=p := by
      apply Classical.byContradiction;intro hn
      simp [atSite,hn] at ha
    have hb := (unseen hz).trans hc
    rcases w.vertical 1 hp with hn|hn
    · obtain ⟨j,hj,hj',_⟩ := (w.low_return hs (by omega) hp hn).2
      have := hit_pos hj' (show j<i by omega)
      unfold p at hz
      omega
    have h₁ := tally_mono s (outgoing p .west) hi
    rw [tally, show outgoing p .west (run s i)=1 by
      simp [outgoing,step,hp,hn,hb,turn,Direction.right]] at h₁
    omega
  have high : tally s (outgoing p .west) n≤1 := by
    let a := move p .west
    have hr : weight a=B := by simp [a,p,porch,move,port,weight];omega
    have hl : level a=2*X-B-2 := by simp [a,p,porch,move,port,level];omega
    have hn : (run s n).pos≠a := by rw [h];simp [a,p,move,Prod.ext_iff];omega
    have h₁ := outgoing_count s n p .west
    rw [show incoming a .west (run s n)=0 by simp [incoming,hn]] at h₁
    have h₂ : tally s (incoming a .west) n≤tally s (atSite a) n := by
      apply tally_le;intro i _
      unfold incoming atSite
      split <;> split <;> first | omega | grind
    have h₃ := w.rim_once hs (.inl hr) hl
    unfold a at h₂ h₃;omega
  have hv : tally s (atSite p) n=4 := by unfold p at *;omega
  have hpar (j : Nat) : (run s j).board p=decide (tally s (atSite p) j%2=1) := by
    induction j with
    | zero => simp [tally,hc]
    | succ j ih =>
      rw [tally,run_succ]
      by_cases e : (run s j).pos=p
      · simp only [step,e,flip_same,atSite,↓reduceIte,ih]
        by_cases h' : tally s (atSite p) j%2=1
        · simp [h',show ¬ (tally s (atSite p) j+1)%2=1 by omega]
        simp [h',show (tally s (atSite p) j+1)%2=1 by omega]
      have hn := Ne.symm e
      simp only [step,flip_other _ hn,atSite,e,↓reduceIte,ih,Nat.add_zero]
  have hb := hpar n
  rw [hv] at hb
  have hc' : (run s n).board (porch X B 1)=false := hb
  rcases w.vertical 1 h with hn|hn
  · exact (w.low_return hs (Nat.le_refl _) h hn).1
  change (step (run s n)).dir=.east at hd
  simp [step,h,hn,hc',turn,Direction.right] at hd

#print axioms Passage.low_return
#print axioms Passage.low_lock
end LangtonsAnt.DiagonalLedger
