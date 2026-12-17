import SnowStraitIff

/-!
# All ties for the least coefficients in the strict interior

The equality classification concerns only the count pair,
not the identity or shape of the initial state.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
open Survey

variable {p q z n d u v T : Nat} {s : State}

theorem face (lo : 5*q<3*p) (hi : p<2*q)
    (h₅ : 5*z≤3*n+6*d+u) (h₂ : 2*z≤n+4*d+v) :
    p*z=q*n+(6*p-8*q)*d+((2*q-p)*u+(3*p-5*q)*v) ↔
      5*z=3*n+6*d+u ∧ 2*z=n+4*d+v := by
  let b := 2*q-p
  let c := 3*p-5*q
  have hb : 0<b := by unfold b; omega
  have hc : 0<c := by unfold c; omega
  have hp : p*z=b*(5*z)+c*(2*z) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul,show b*5+c*2=p by unfold b c;omega]
  have hq : q*n+(6*p-8*q)*d+(b*u+c*v)=b*(3*n+6*d+u)+c*(n+4*d+v) := by
    have h₁ : q*n=b*3*n+c*n := by rw [←Nat.add_mul,show b*3+c=q by unfold b c;omega]
    have h₂ : (6*p-8*q)*d=b*6*d+c*4*d := by
      rw [←Nat.add_mul,show b*6+c*4=6*p-8*q by unfold b c;omega]
    simp only [Nat.mul_add,←Nat.mul_assoc]
    omega
  change p*z=q*n+(6*p-8*q)*d+(b*u+c*v) ↔ _
  rw [hp,hq]
  have h₁ := Nat.mul_le_mul_left b h₅
  have h₃ := Nat.mul_le_mul_left c h₂
  constructor
  · intro he
    have hk : 5*z<3*n+6*d+u → b*(5*z)<b*(3*n+6*d+u) :=
      fun h => Nat.mul_lt_mul_of_pos_left h hb
    have hl : 2*z<n+4*d+v → c*(2*z)<c*(n+4*d+v) :=
      fun h => Nat.mul_lt_mul_of_pos_left h hc
    omega
  rintro ⟨hx,hy⟩
  rw [hx,hy]

theorem whole_ties (lo : 5*q<3*p) (hi : p<2*q) (s : State) (T n : Nat) :
    p*gain s T n=q*n+(6*p-8*q)*marks s T n+(10*p-13*q) ↔
      n=8*marks s T n+13 ∧ gain s T n=6*marks s T n+10 := by
  have h := face lo hi (Wake.all s T n) (Tiller.all s T n)
  rw [show (2*q-p)*11+(3*p-5*q)*7=10*p-13*q by omega] at h
  exact h.trans (by omega)

theorem positive_ties (lo : 5*q<3*p) (hi : p<2*q) (ht : 0<T) (s : State) (n : Nat) :
    p*gain s T n=q*n+(6*p-8*q)*marks s T n+(9*p-12*q) ↔
      n=8*marks s T n+12 ∧ gain s T n=6*marks s T n+9 := by
  have h := face lo hi (Wake.positive s ht n) (Tiller.positive ht s n)
  rw [show (2*q-p)*9+(3*p-5*q)*6=9*p-12*q by omega] at h
  exact h.trans (by omega)

theorem regular_ties (lo : 5*q<3*p) (hi : p<2*q) (ht : 3≤T)
    (h : Tiller.Regular s T n) :
    p*gain s T n=q*n+(6*p-8*q)*marks s T n+(6*p-8*q) ↔
      n=8*marks s T n+8 ∧ gain s T n=6*marks s T n+6 := by
  have hx := face lo hi
    (Windward.quiet ht (fun i hl hu he => he.2.2 (h i hl hu he.2.1))) (Tiller.regular ht h)
  rw [show (2*q-p)*6+(3*p-5*q)*4=6*p-8*q by omega] at hx
  exact hx.trans (by omega)

#print axioms face
#print axioms whole_ties
#print axioms positive_ties
#print axioms regular_ties
end LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
