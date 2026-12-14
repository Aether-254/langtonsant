import DiagonalLower

/-!
The roof throat, unlike an arbitrary inner throat, cannot be opened from
the western half-space at will. Its opening is preceded by an earlier opening
one notch below, and a specific two-turn relaunch at the adjacent port.
-/
namespace LangtonsAnt.DiagonalLedger
variable {s : State} {X B : Int} {r n t : Nat}

theorem only_hit {f : State → Nat} (h : tally s f n≤1)
    (ht : t<n) (he : f (run s t)=1) : tally s f t=0 := by
  have h' := tally_mono s f ht
  rw [tally,he] at h';omega

private theorem Passage.top_turn (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (hr : 0<r) (ht : t+1<n)
    (h : (run s t).pos=porch X B r) (he : (run s (t+1)).dir=.east) :
    (run s t).dir=.north ∧ (run s t).board (porch X B r)=false := by
  let p := porch X B r
  let a := move p .north
  have np : s.pos≠p := by
    intro e;rw [show s.pos=porch X B r from e,porch_level] at hs;omega
  have hc : s.board p=false := by apply w.clear;simp [p,porch,port,move];omega
  have hh : (run s (t+1)).pos=port X B r := by
    change move (run s t).pos (run s (t+1)).dir=_
    rw [h,he];simp [porch,move]
  have hm : tally s (incoming (port X B r) .east) n≤1 := by
    rw [w.upper.1];exact ink_le _ _
  have hz := only_hit hm ht (show incoming (port X B r) .east (run s (t+1))=1 by
    simp only [incoming,hh,he,true_and,↓reduceIte])
  rcases w.vertical r h with hd|hd
  · refine ⟨hd,?_⟩
    change (step (run s t)).dir=.east at he
    cases hb : (run s t).board (porch X B r) <;>
      simp [step,h,hd,hb,turn,Direction.left] at he ⊢
  have hb : (run s t).board p=true := by
    change (step (run s t)).dir=.east at he
    cases hc' : (run s t).board p <;>
      simp [step,h,hd,show (run s t).board (porch X B r)=_ from hc',turn,Direction.right] at he ⊢
  have hv : 0<tally s (atSite p) t := by
    apply Nat.pos_of_ne_zero;intro e
    have h' := (unseen e).trans hc
    simp [hb] at h'
  obtain ⟨i,hi,he',hz'⟩ := tally_appears hv
  have hp : (run s i).pos=porch X B r := by
    apply Classical.byContradiction;intro e
    simp [atSite,p,e] at he'
  rcases w.vertical r hp with hd'|hd'
  · have hb' : (run s i).board (porch X B r)=false := (unseen hz').trans hc
    have hn : (run s (i+1)).dir=.east := by
      change (step (run s i)).dir=_
      simp [step,hp,hd',hb',turn,Direction.right]
    have hn' : (run s (i+1)).pos=port X B r := by
      change move (run s i).pos (run s (i+1)).dir=_
      rw [hp,hn];simp [porch,move]
    have h' := tally_zero hz (show i+1<t+1 by omega)
    simp only [incoming,hn,hn',true_and,↓reduceIte] at h'
    contradiction
  obtain ⟨j,hj,hj'⟩ := pred_at np h hd
  obtain ⟨k,hk,hk'⟩ := pred_at np hp hd'
  have htop : weight a=B+2*(r:Int) := by simp [weight,a,p,porch,port,move];omega
  have hlev : level a=2*X-B-2 := by simp [level,a,p,porch,port,move];omega
  have hm' := w.rim_once hs (.inr htop) hlev
  have hn := only_hit hm' (show j<n by omega)
    (show atSite a (run s j)=1 by simp [atSite,show (run s j).pos=a from hj'])
  have hn' := hit_pos (show (run s k).pos=a from hk') (show k<j by omega)
  omega

theorem Passage.roof_origin (w : Passage s X B (r+1) n)
    (hs : level s.pos<2*X-B-2) (ht : t<n) (h : (run s t).pos=throat X B (r+1)) :
    ∃ i j, i<j ∧ j+3=t ∧ (run s i).pos=throat X B r ∧
      (run s j).pos=port X B r ∧ (run s j).dir=.east ∧ (run s j).board (port X B r)=true ∧
      (run s (j+1)).pos=porch X B (r+1) ∧ (run s (j+1)).dir=.north ∧
      (run s (j+2)).pos=port X B (r+1) ∧ (run s (j+2)).dir=.east := by
  have ne (k : Nat) : s.pos≠port X B k := by
    intro e;rw [e,port_level] at hs;omega
  have hp : s.pos≠porch X B (r+1) := by
    intro e;rw [e,porch_level] at hs;omega
  have hc : s.board (throat X B (r+1))=false := by
    apply w.clear;simp [throat,port,move];omega
  have hm := w.pair.front_ink (throat_level X B (r+1)) hc
  have hz := only_hit (show tally s (atSite (throat X B (r+1))) n≤1 by rw [hm];exact ink_le _ _) ht
    (show atSite (throat X B (r+1)) (run s t)=1 by simp [atSite,h])
  have west (i : Nat) (hi : i<t) (he : (run s i).pos=port X B r) :
      (run s i).dir=.east := by
    have hh := w.pair.horizontal (port_level X B r) i he
    have hn : (run s i).dir≠.west := by
      intro e
      obtain ⟨a,ha,ha'⟩ := pred_at (ne r) he e
      have ha'' : (run s a).pos=throat X B (r+1) := by
        rw [ha'];exact (next_throat X B r).symm
      have := hit_pos ha'' (show a<t by omega)
      omega
    cases hd : (run s i).dir <;> simp [hd,Direction.horizontal] at hh hn ⊢
  obtain ⟨a,ha,ha',ha'',_⟩ := w.birth (r+1) ht h
  obtain ⟨u,hu,hu'⟩ := pred_at (ne (r+1)) ha' ha''
  have hu'' : (run s u).pos=porch X B (r+1) := hu'
  have hh := (w.top_turn hs (by omega) (show u+1<n by omega) hu'' (by rw [←hu];exact ha'')).1
  obtain ⟨j,hj,hj'⟩ := pred_at hp hu'' hh
  have hj'' : (run s j).pos=port X B r := by
    rw [hj'];apply Prod.ext <;> simp [back,move,porch,port] <;> omega
  have he := west j (by omega) hj''
  have hb : (run s j).board (port X B r)=true := by
    rw [hj] at hh
    change (step (run s j)).dir=.north at hh
    cases hc' : (run s j).board (port X B r) <;>
      simp [step,hj'',he,hc',turn,Direction.right] at hh ⊢
  have hwhite : s.board (port X B r)=false := by apply w.clear;simp [port];omega
  have hseen : 0<tally s (atSite (port X B r)) j := by
    apply Nat.pos_of_ne_zero;intro e
    have := (unseen e).trans hwhite
    simp [hb] at this
  obtain ⟨b,hb',hb'',hz'⟩ := tally_appears hseen
  have he' : (run s b).pos=port X B r := by
    apply Classical.byContradiction;intro e;simp [atSite,e] at hb''
  have hdir := west b (by omega) he'
  have hcol := (unseen hz').trans hwhite
  have ho : (run s (b+1)).pos=throat X B r := by
    change (step (run s b)).pos=_
    simp [step,he',hdir,hcol,turn,Direction.right,throat]
  have hlt : b+1<j := by
    have hn : b+1≠j := by
      intro e;rw [e,hj''] at ho
      have hw := port_level X B r
      rw [ho,throat_level] at hw
      omega
    omega
  have hja : j+2=a := by omega
  exact ⟨b+1,j,hlt,by omega,ho,hj'',he,hb,by rw [←hj];exact hu'',by rw [←hj];exact hh,
    by rw [hja];exact ha',by rw [hja];exact ha''⟩

theorem Passage.roof_cascade (w : Passage s X B (r+1) n)
    (hs : level s.pos<2*X-B-2) :
    ink (run s n) (throat X B (r+1)) ≤ ink (run s n) (throat X B r) := by
  have eq (k : Nat) := w.pair.front_ink (throat_level X B k)
    (w.clear _ (by simp [throat,port,move];omega))
  by_cases he : ink (run s n) (throat X B (r+1))=0
  · omega
  have hp := ink_le (run s n) (throat X B (r+1))
  rw [←eq] at he
  obtain ⟨t,ht,hp',_⟩ := tally_appears (Nat.pos_of_ne_zero he)
  have hx : (run s t).pos=throat X B (r+1) := by
    apply Classical.byContradiction;intro e;simp [atSite,e] at hp'
  obtain ⟨i,_,hi,hj,ho,_⟩ := w.roof_origin hs ht hx
  have := hit_pos ho (show i<n by omega)
  rw [←eq r];omega

#print axioms Passage.roof_origin
#print axioms Passage.roof_cascade
end LangtonsAnt.DiagonalLedger
