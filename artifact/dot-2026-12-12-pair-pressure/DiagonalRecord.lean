import DiagonalLower

/-!
# The last launch at maximal paired traffic

At equality the final east-to-record pulse consists of exactly three steps
from a western porch. It cannot use the floor-adjacent launch or the roof.
-/
namespace LangtonsAnt.DiagonalLedger
variable {s : State} {X B : Int} {r n u : Nat}

theorem Advance.launch (w : Advance s X B r n) (hu : u+1<n)
    (wf : Passage s X B r u)
    (after : ∀ i, u<i → i≤n → 2*X-B≤level (run s i).pos) :
    ∃ k, 1≤k ∧ k≤r ∧ (run s u).pos=porch X B k ∧
      (run s (u+1)).pos=port X B k ∧ (run s (u+1)).dir=.east ∧
      (run s u).board (port X B k)=false ∧
      (run s (u+2)).pos=throat X B k ∧ (run s (u+2)).dir=.south := by
  have hp := wf.pair.stop
  have hx := after (u+1) (by omega) (by omega)
  have mv : (run s (u+1)).pos = move (run s u).pos (run s (u+1)).dir := rfl
  have he : level (run s (u+1)).pos=2*X-B ∧ (run s (u+1)).dir=.east := by
    have hw := wf.pair.aligned.trans (axisParity_run s (u+1)).symm
    cases hd : (run s (u+1)).dir <;> rw [hd] at mv <;>
      simp only [level,mv,axisParity,hd,Direction.horizontal,Bool.false_eq_true,
        ↓reduceIte,move,weight,and_true,reduceCtorEq] at hp hx hw ⊢ <;> omega
  rw [he.2] at mv
  let k := ((run s (u+1)).pos.1-X).toNat
  have hh : 1≤k ∧ k≤r ∧ (run s (u+1)).pos=port X B k := by
    have lo := (w.band u (by omega)).1
    have hi := (w.band (u+1) (by omega)).2
    have hl := he.1
    simp only [Prod.ext_iff,port,level,weight,k,mv,move] at lo hi hl ⊢
    omega
  obtain ⟨hl,hi,hk⟩ := hh
  have head : (run s u).pos=porch X B k := by rw [porch,←hk,mv];simp [move]
  have hc : (run s (u+1)).board (port X B k)=false := by
    have h := after (u+2) (by omega) hu
    cases hb : (run s (u+1)).board (port X B k) with
    | false => rfl
    | true =>
      change 2*X-B≤level (step (run s (u+1))).pos at h
      simp only [step,hk,he.2,hb,turn,Direction.left,↓reduceIte] at h
      simp only [level,move,port] at h
      omega
  have hne : port X B k≠(run s u).pos := by
    intro e;rw [←e,port_level] at hp;omega
  have hc' : (run s u).board (port X B k)=false := by
    change flip (run s u).board (run s u).pos _=_ at hc
    rw [flip_other _ hne] at hc
    exact hc
  refine ⟨k,hl,hi,head,hk,he.2,hc',?_⟩
  change (step (run s (u+1))).pos=_ ∧ (step (run s (u+1))).dir=_
  simp only [step,hk,he.2,hc,turn,Direction.right,Bool.false_eq_true,↓reduceIte,throat,and_self]

/-- The last pulse at equality in the paired traffic bound. -/
theorem Advance.maximal (w : Advance s X B r n) (hr : 0<r)
    (hs : level s.pos<2*X-B-2)
    (he : tally s (layer (2*X-B)) n=3*r-1) :
    ∃ u k, n=u+3 ∧ Passage s X B r u ∧ Full (run s u) X B r ∧
      2≤k ∧ k<r ∧ (run s u).pos=porch X B k ∧
      (run s (u+1)).pos=port X B k ∧ (run s (u+1)).dir=.east ∧
      (run s (u+2)).pos=throat X B k ∧ (run s (u+2)).dir=.south ∧
      (run s n).pos=port (X+1) B k ∧ (run s n).dir=.east := by
  obtain ⟨u,hu,wf,after,eq⟩ := w.last
  have full := (wf.capacity hr).2.mp (by omega)
  obtain ⟨k,hk,kr,hp,ha,hd,hc,ho,hsouth⟩ := w.launch hu wf after
  have hi : k<r := by
    apply Nat.lt_of_not_ge;intro h
    have hb := full.2.1
    rw [show r=k by omega] at hb
    simp [ink,hc] at hb
  have hl : 2≤k := by
    apply Nat.le_of_not_gt;intro h
    have h₁ : k=1 := by omega
    subst k
    have he' := wf.ledger 1
    rw [full.2.2.1 1 (by decide) kr,full.2.2.1 2 (by decide) hi,
      full.2.2.2 1 (by decide) hi] at he'
    have hbad := wf.low_lock hs hp (by omega) hd
    simp [hc] at hbad
  have hcol : (run s (u+2)).board (throat X B k)=true := by
    have hc' := full.2.2.1 k hk kr
    have hb : (run s u).board (throat X B k)=true := by
      cases h' : (run s u).board (throat X B k) <;> simp [ink,h'] at hc' ⊢
    have hn : throat X B k≠(run s (u+1)).pos := by
      intro e;rw [ha] at e
      have hh := throat_level X B k
      rw [e,port_level] at hh
      omega
    have hn' : throat X B k≠(run s u).pos := by
      intro e;have h' := wf.pair.stop
      rw [←e,throat_level] at h';omega
    change flip (run s (u+1)).board (run s (u+1)).pos _=_
    rw [flip_other _ hn]
    change flip (run s u).board (run s u).pos _=_
    rw [flip_other _ hn',hb]
  have reach : (run s (u+3)).pos=port (X+1) B k ∧ (run s (u+3)).dir=.east := by
    change (step (run s (u+2))).pos=_ ∧ (step (run s (u+2))).dir=_
    simp only [step,ho,hsouth,hcol,turn,Direction.left,↓reduceIte,and_true]
    apply Prod.ext <;> simp only [port,throat,move] <;> omega
  have hn : n=u+3 := by
    have h₁ : u+2<n := by
      apply Nat.lt_of_not_ge;intro h'
      have hr' := w.record
      rw [show n=u+2 by omega,ho,throat_level] at hr'
      omega
    apply Nat.le_antisymm _ h₁
    apply Nat.le_of_not_gt;intro h'
    have h'' := w.prior (u+3) h'
    rw [reach.1,port_level] at h''
    omega
  exact ⟨u,k,hn,wf,full,hl,hi,hp,ha,hd,ho,hsouth,by rw [hn];exact reach⟩

theorem Advance.span14_maximal (w : Advance s X B 7 n)
    (hs : level s.pos<2*X-B-2)
    (he : tally s (layer (2*X-B)) n=20) :
    B+4≤weight (run s n).pos ∧ weight (run s n).pos≤B+12 ∧ (run s n).dir=.east := by
  obtain ⟨_,k,_,_,_,hk,hr,_,_,_,_,_,hp,hd⟩ := w.maximal (by decide) hs he
  rw [hp,port_weight]
  exact ⟨by omega,by omega,hd⟩

#print axioms Advance.launch
#print axioms Advance.maximal
#print axioms Advance.span14_maximal
end LangtonsAnt.DiagonalLedger
