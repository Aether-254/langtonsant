import RecordOblique

/-!
# Mixed-parity primitive directions double the divisibility condition

For a signed permutation of k(x,y), with x,y coprime, positive
and of opposite parity, every positive eventual record period q
satisfies 2P ∣ qk.  Thus at k=2 no shorter signal can be hidden.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U q P T k x y : Nat} {v : Point}

theorem SignalCycle.mixed (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) (hp : 0<P) (hh : HighwayFrom s T P v)
    (hx : v.1.natAbs=k*x) (hy : v.2.natAbs=k*y)
    (hk : 0<k) (h₁ : 0<x) (h₂ : 0<y)
    (hc : Nat.Coprime x y) (hm : x%2≠y%2) :
    2*P∣q*k ∧ q%4=0 ∧ 84*x≤q ∧ 84*y≤q := by
  have hn : v.1.natAbs≠v.2.natAbs := by
    intro he
    rw [hx,hy] at he
    exact hm (congrArg (·%2) (Nat.mul_left_cancel hk he))
  obtain ⟨he,i,j,_,_,_,hi,hj,ha,hb,pi,pj⟩ := h.oblique_mass hs hq hh
    (hx.symm ▸ Nat.mul_pos hk h₁) (hy.symm ▸ Nat.mul_pos hk h₂) hn
  have hd := h.even_divides hq he hh
  rw [hx,hy,Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one] at hd
  obtain ⟨e,hd⟩ := hd
  have hpos : 0<e := by
    have : 0<P*e := hd ▸ Nat.mul_pos hq hk
    exact Nat.pos_of_mul_pos_left this
  rw [hx,←Nat.mul_assoc,hd,Nat.mul_assoc] at hi
  rw [hy,←Nat.mul_assoc,hd,Nat.mul_assoc] at hj
  have hi' := Nat.mul_left_cancel hp hi
  have hj' := Nat.mul_left_cancel hp hj
  subst i j
  rw [Nat.mul_mod] at pi pj
  have hh' : e%2=0 := by
    by_cases ho : e%2=1
    · rw [ho,Nat.one_mul,Nat.mod_mod] at pi pj
      omega
    omega
  rw [hh',Nat.zero_mul] at pi
  have hx' := Nat.mul_le_mul_right x (show 2≤e by omega)
  have hy' := Nat.mul_le_mul_right y (show 2≤e by omega)
  refine ⟨⟨e/2,?_⟩,by omega,by omega,by omega⟩
  rw [hd,Nat.mul_comm 2 P,Nat.mul_assoc,show 2*(e/2)=e by omega]

theorem mixed_record_period (hs : InkRectangle s a b c d)
    (hp : 0<P) (hh : HighwayFrom s T P v)
    (hx : v.1.natAbs=2*x) (hy : v.2.natAbs=2*y)
    (h₁ : 0<x) (h₂ : 0<y)
    (hc : Nat.Coprime x y) (hm : x%2≠y%2) (q : Nat) :
    (∃ u, SignalCycle s a b c d u q) ↔ P∣q := by
  constructor
  · rintro ⟨u,hu⟩
    by_cases hz : q=0
    · rw [hz];exact Nat.dvd_zero _
    have hd := (hu.mixed hs (by omega) hp hh hx hy (by decide) h₁ h₂ hc hm).1
    rw [Nat.mul_comm q 2] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd
  rintro ⟨i,rfl⟩
  obtain ⟨u,_,hu,_⟩ := event_schedule hh a b c d
  exact ⟨u,fun _ ht => SignalCycle.iterate hu ht i⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.mixed
#print axioms LangtonsAnt.FinitePassage.Span.mixed_record_period
