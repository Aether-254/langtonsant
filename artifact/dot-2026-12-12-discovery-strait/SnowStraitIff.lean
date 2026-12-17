import SnowStraitContact

/-!
# Necessary and sufficient tariffs, including endpoints

p weights discoveries; q weights elapsed queries. The
preexisting predicate Spiral.Price takes q before p.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
open Survey Rail

variable {p q a C r l M : Nat}

theorem necessary (h : ∀ B, p*(6*B+r)≤q*(8*B+l)+a*B+C) :
    6*p≤8*q+a ∧ r*p≤l*q+C := by
  let k := q*l+C+1
  have hk := h k
  rw [Nat.mul_add p,Nat.mul_add q,←Nat.mul_assoc p 6,←Nat.mul_assoc q 8,
      Nat.mul_comm p 6,Nat.mul_comm q 8] at hk
  constructor
  · apply Nat.le_of_not_lt
    intro he
    have ht := Nat.mul_le_mul_right k (show 8*q+a+1≤6*p by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at ht
    omega
  have hz := h 0
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_comm p r,Nat.mul_comm q l] using hz

theorem board_iff (lo : 5*q≤3*p) (hi : p≤2*q) :
    Spiral.Price q p a C ↔ 6*p≤8*q+a ∧ 10*p≤13*q+C := by
  refine ⟨?_,fun h => board lo hi h.1 h.2⟩
  intro h
  apply necessary
  intro B
  obtain ⟨hd,hb,hv,_⟩ := Tiller.contacts B
  rw [Tiller.from_zero] at hv
  have hx := h (evenLine B) hd (8*B+13)
  rw [hb,hv] at hx
  exact hx

theorem active_iff (lo : 5*q≤3*p) (hi : p≤2*q) :
    Winding.Fare.Active q p a C ↔ 6*p≤8*q+a ∧ 10*p≤13*q+C :=
  Winding.Fare.identical.symm.trans (board_iff lo hi)

variable {A : State → Prop}

theorem whole_iff (scope : ∀ f : FiniteState, A f.toState)
    (lo : 5*q≤3*p) (hi : p≤2*q) :
    (∀ (s : State) T n, A s → p*gain s T n≤q*n+a*marks s T n+C) ↔
      6*p≤8*q+a ∧ 10*p≤13*q+C := by
  refine ⟨?_,fun h s T n _ => whole lo hi h.1 h.2 s T n⟩
  intro h
  apply necessary
  intro B
  obtain ⟨_,_,hv,hm,_⟩ := Tiller.contacts B
  have hx := h _ 0 (8*B+13) (scope (evenLine B))
  rw [hv,hm] at hx
  exact hx

theorem positive_iff (scope : ∀ f : FiniteState, A f.toState)
    (lo : 5*q≤3*p) (hi : p≤2*q) :
    (∀ (s : State) T n, A s → 0<T → p*gain s T n≤q*n+a*marks s T n+C) ↔
      6*p≤8*q+a ∧ 9*p≤12*q+C := by
  refine ⟨?_,fun h s _ n _ ht => positive lo hi h.1 h.2 ht s n⟩
  intro h
  apply necessary
  intro B
  obtain ⟨_,_,_,_,hv,hm⟩ := Tiller.contacts B
  have hx := h _ 1 (8*B+12) (scope (evenLine B)) (by omega)
  rw [hv,hm] at hx
  exact hx

theorem regular_iff (scope : ∀ f : FiniteState, A f.toState)
    (lo : 5*q≤3*p) (hi : p≤2*q) :
    (∀ (s : State) T n, A s → M≤T → 3≤T → Tiller.Regular s T n →
      p*gain s T n≤q*n+a*marks s T n+C) ↔ 6*p≤8*q+a ∧ 6*p≤8*q+C := by
  refine ⟨?_,fun h _ _ _ _ _ ht hr => regular lo hi h.1 h.2 ht hr⟩
  intro h
  apply necessary
  intro B
  obtain ⟨f,T,_,_,ht,hr,hv,hm⟩ := late M B
  have hx := h _ _ _ (scope f) (by omega) (by omega) hr
  rw [hv,hm] at hx
  exact hx

#print axioms necessary
#print axioms board_iff
#print axioms active_iff
#print axioms whole_iff
#print axioms positive_iff
#print axioms regular_iff
end LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
