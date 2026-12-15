import RecordShortClock

/-!
# Restrictions on a translating witness from its record cycle

The physical period need not be primitive, and the periods of
the two signals need not start at the same time.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U q P T : Nat} {v : Point}

theorem SignalCycle.odd_speed (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63)
    (hh : HighwayFrom s T P v) :
    P=2*q*v.1.natAbs ∧ P=2*q*v.2.natAbs := by
  have hq : 0<2*q := by omega
  obtain ⟨hx,hy⟩ := h.two.even_mass hq (by omega) hh (Nat.le_refl U)
  have he := h.one hs ho hi (Nat.le_refl U)
  obtain ⟨ax,ay⟩ := h.odd_rises ho (Nat.le_refl U)
  rw [ax,he,Nat.mul_one] at hx
  rw [ay,he,Nat.mul_one] at hy
  exact ⟨hx,hy⟩

theorem SignalCycle.oblique_mass (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) (hh : HighwayFrom s T P v)
    (hx : 0<v.1.natAbs) (hy : 0<v.2.natAbs) (hn : v.1.natAbs≠v.2.natAbs) :
    q%2=0 ∧ ∃ i j : Nat, 0<i ∧ 0<j ∧ i≠j ∧
      P*i=q*v.1.natAbs ∧ P*j=q*v.2.natAbs ∧
      42*i≤q ∧ 42*j≤q ∧ i%2=q/2%2 ∧ j%2=q/2%2 := by
  have he : q%2=0 := Classical.byContradiction (fun ho => hn (h.odd_diagonal ho hh))
  obtain ⟨ax,ay⟩ := h.even_mass hq he hh (Nat.le_refl U)
  obtain ⟨⟨h₁,p₁⟩,⟨h₂,p₂⟩⟩ := h.even_price hs he (Nat.le_refl U)
  have hx' : 0<rise s a b U q := by
    have hl := ax.symm ▸ Nat.mul_pos hq hx
    exact Nat.pos_of_mul_pos_left hl
  have hy' : 0<rise (rotateState .east s) c d U q := by
    have hl := ay.symm ▸ Nat.mul_pos hq hy
    exact Nat.pos_of_mul_pos_left hl
  refine ⟨he,_,_,hx',hy',?_,ax,ay,h₁,h₂,p₁ hx',p₂ hy'⟩
  intro hi
  rw [hi] at ax
  exact hn (Nat.mul_left_cancel hq (ax.symm.trans ay))

theorem SignalCycle.oblique (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q) (hh : HighwayFrom s T P v)
    (hx : 0<v.1.natAbs) (hy : 0<v.2.natAbs) (hn : v.1.natAbs≠v.2.natAbs) :
    126≤q ∧ (q%4=0 → 168≤q) ∧
      (q<168 → q%4=2 ∧
        (v.1.natAbs=3*v.2.natAbs ∨ v.2.natAbs=3*v.1.natAbs)) := by
  obtain ⟨h₀,i,j,h₁,h₂,h₃,ax,ay,h₄,h₅,h₆,h₇⟩ := h.oblique_mass hs hq hh hx hy hn
  refine ⟨by omega,by omega,?_⟩
  intro hl
  refine ⟨by omega,?_⟩
  have : (i=3 ∧ j=1) ∨ (i=1 ∧ j=3) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    apply Nat.mul_left_cancel hq
    rw [Nat.mul_left_comm q 3,←ax,←ay,Nat.mul_one,Nat.mul_comm]
  right
  apply Nat.mul_left_cancel hq
  rw [Nat.mul_left_comm q 3,←ax,←ay,Nat.mul_one,Nat.mul_comm]

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.odd_speed
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.oblique_mass
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.oblique
