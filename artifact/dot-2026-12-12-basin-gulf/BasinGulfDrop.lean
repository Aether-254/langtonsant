import BasinGulfRank

/-!
# A first deficient column and its actual minimum

The cutoff k only selects the first column X. The rank used in
the record is the full minimum X+y of that column, possibly less
than k. A sharp witness has anchor rank exactly X+y+14.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

structure Drop (s : State) (q : Bool) (A X y : Int) : Prop where
  side : A≤X
  low : At s q X y
  least : ∀ b, At s q X b → y≤b
  prior : ∀ ⦃t z⦄, A≤t → t<X → At s q t z → X+y<t+z

structure Sharp (s : State) (w : Nat) (q : Bool) (x a X y : Int) : Prop where
  first : Breach s q x a X y
  gap : x+a=X+y+14
  edge : Trigger s w q X y
  bounce : Cape.Bounce s q X y

def Samples (s : State) (w : Nat) (q : Bool) (R : Int → Int → Prop) :=
  ∀ A k : Int, ∃ x a X y, A≤x ∧ Sharp s w q x a X y ∧ R k (X+y)

variable {s : State} {q : Bool} {w : Nat} {A X y x a k : Int}

theorem first_drop (h : Cap s w) (hp : ∃ t z, A≤t ∧ At s q t z ∧ t+z≤k) :
    ∃ X y, Drop s q A X y ∧ X+y≤k := by
  let P := fun i : Nat => ∃ z, At s q (A+i) z ∧ A+i+z≤k
  obtain ⟨t,z,ht,hu,hz⟩ := hp
  have hh : P (t-A).toNat := by
    unfold P
    rw [show A+(t-A).toNat=t by omega]
    exact ⟨z,hu,hz⟩
  obtain ⟨n,⟨b,hb,hk⟩,hm⟩ := exists_first_nat P ⟨_,hh⟩
  obtain ⟨y,hy,_,hl⟩ := h.thin.low hb
  refine ⟨A+n,y,⟨by omega,hy,hl,?_⟩,by omega⟩
  intro u v ha hc hv
  apply Int.lt_of_not_ge
  intro hh
  apply hm (u-A).toNat (by omega)
  unfold P
  rw [show A+(u-A).toNat=u by omega]
  exact ⟨v,hv,by omega⟩

theorem Drop.sharp (d : Drop s q A X y) (h : Cap s w) (hw : w≤11)
    (hs : s.pos.1<A) (hc : Clear s A) (hx : A≤x) (he : x≤X)
    (ha : At s q x a) (hr : x+a=X+y+14) : Sharp s w q x a X y := by
  have hu : x<X := by
    by_cases hh : x=X
    · subst x;have := h.thin.signed d.low ha;omega
    omega
  have hb : Breach s q x a X y := by
    refine ⟨by omega,fun p hp => hc _ (by omega),ha,hu,d.low,d.least,by omega,?_⟩
    intro t z ht hv hz
    have := d.prior (by omega) hv hz
    omega
  exact ⟨hb,hr,hb.trigger h hw,hb.bounce (h.relax hw)⟩

theorem Samples.records {R : Int → Int → Prop} (h : Samples s w q R) : Records s w q := by
  intro A
  obtain ⟨x,a,X,y,hx,b,_⟩ := h A 0
  exact ⟨x,a,X,y,hx,b.first,b.edge,b.bounce⟩

end LangtonsAnt.Basin.Gulf
