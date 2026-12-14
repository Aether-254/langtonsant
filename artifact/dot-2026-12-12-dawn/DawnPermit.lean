import DawnBounds
import DawnContacts

/-!
# Refuting a translated pose by one known mismatching bit

For partial masks, both probed sites need a proof that they are free of
passive ink. Once all launch costs are accounted for, that ink is empty.
The launch-time source and present target are kept distinct even when
the walk has already flipped one or both of them.
-/

namespace LangtonsAnt.FreshPieces.Dawn
open EastExcursionReplay

variable {s : State} {P t e f n r₁ r₂ r₃ b u a : Nat}
  {X Y y parity : Int} {W : Ink} {full : Bool}

theorem empty_ink {s' : State} (ha : Linked X Y parity 0 r₁ r₂ r₃ s' b W) (r : Point) :
    ¬ W r := by
  intro h
  obtain ⟨k,m,_,_,_,_,_,_,hk,hm,_⟩ := ha.stash.take h
  omega

private theorem mismatch_impossible {s₀ s' : State} {r : Point}
    (hb : ∀ p : Point, X≤p.1 → s'.board (addPoint p (3,y)) = s₀.board p)
    (ha : Linked X Y parity n r₁ r₂ r₃ s' b W)
    (hi : Initial X Y s₀ a W)
    (hc : Eight.Clear X Y u W)
    (hn : full=true → n=0)
    (hy : -3≤y ∧ y≤3)
    (hr : 0≤r.1 ∧ r.1<13 ∧ -20≤r.2)
    (hknown : full=true ∨ u.testBit (Eight.cell r)=true ∧
      (b ||| u).testBit (Eight.cell (r.1+3,r.2+y))=true) :
    a.testBit (Eight.cell r)=b.testBit (Eight.cell (r.1+3,r.2+y)) := by
  let p := (X+r.1,Y+r.2)
  let q := addPoint p (3,y)
  have hp : rel X Y p=r := by rw [Prod.ext_iff];simp only [rel,p]; omega
  have hq : rel X Y q=(r.1+3,r.2+y) := by
    simp only [rel,p,q,addPoint,Prod.ext_iff]; omega
  have hpx : X≤p.1 := by dsimp [p]; omega
  have hqx : X≤q.1 := by dsimp [q,p,addPoint]; omega
  have hpf : Eight.Frame (rel X Y p) := by rw [hp]; unfold Eight.Frame; omega
  have hqf : Eight.Frame (rel X Y q) := by rw [hq]; simp only [Eight.Frame]; omega
  have hclean : ¬W p ∧ ¬W q := by
    rcases hknown with h|⟨hu,hbu⟩
    · have he := hn h
      subst n
      exact ⟨empty_ink ha p,empty_ink ha q⟩
    · refine ⟨hc p ⟨hpf,by rw [hp]; exact hu⟩,?_⟩
      have h := (Eight.live_or X Y b u q).mp ⟨hqf,by rw [hq]; exact hbu⟩
      exact h.elim (ha.disj q) (hc q)
  have hsrc := hi p hpx
  have htgt := ha.board q hqx
  simp only [hclean.1,or_false,Eight.live,hpf,true_and] at hsrc
  simp only [hclean.2,or_false,Eight.live,hqf,true_and] at htgt
  rw [hp] at hsrc
  rw [hq] at htgt
  have hh : s'.board q=s₀.board p := hb p hpx
  rw [hh] at htgt
  exact Bool.eq_iff_iff.mpr (hsrc.symm.trans htgt)

theorem before_end (h : Data s P X y) (hx : (run s (e+1)).pos=(X,Y))
    (hd : (run s (e+1)).dir=.east)
    (ha : Linked X Y parity n r₁ r₂ r₃ (run s t) b W)
    (hi : Initial X Y (run s (e+1)) a W)
    (hc : Eight.Clear X Y u W)
    (hn : full=true → n=0) (hf : t+f=e+1+134) (ht : t≤e+1+P)
    (hpermit : permit full f b u a (rel X Y (run s t).pos) (run s t).dir=true) :
    t<e+1+P := by
  apply Nat.lt_of_le_of_ne ht
  intro he
  subst t
  obtain ⟨hp,hd',hb⟩ := far_mirror h.orbit (show 0≤(3:Int) by decide) h.far h.white (e+1)
  have hfinal : rel X Y (run s (e+1+P)).pos=(3,y) := by
    rw [hp,hx]; simp [rel,addPoint]; omega
  rw [hfinal,hd',hd,permit,ite_eq_left (show f=8 ∨ f=4 ∨ f=0 by have := h.periods; omega),
    ite_eq_left ⟨rfl,rfl,h.drift⟩] at hpermit
  obtain ⟨r,_,hbad⟩ := List.any_eq_true.mp hpermit
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at hbad
  exact hbad.2 (mismatch_impossible hb ha hi hc hn h.drift hbad.1.1 hbad.1.2)

#print axioms before_end

end LangtonsAnt.FreshPieces.Dawn
