import SnowTillerSharp

/-!
# Interpolation between the all-window laws

Here p is the discovery weight and q the time weight.
The two integral rows have determinant −1, so no rounding
or division is needed anywhere in the wedge.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
open Ink Survey

variable {p q a C z u v n d T : Nat} {s : State}

theorem mix (lo : 5*q≤3*p) (hi : p≤2*q) (ha : 6*p≤8*q+a)
    (hc : (2*q-p)*u+(3*p-5*q)*v≤C)
    (h₅ : 5*z≤3*n+6*d+u) (h₂ : 2*z≤n+4*d+v) :
    p*z≤q*n+a*d+C := by
  let b := 2*q-p
  let c := 3*p-5*q
  have hp : p=b*5+c*2 := by unfold b c; omega
  have hq : q=b*3+c := by unfold b c; omega
  have hb : b*6+c*4≤a := by unfold b c; omega
  change b*u+c*v≤C at hc
  have hl := Nat.mul_le_mul_left b h₅
  have hu := Nat.mul_le_mul_left c h₂
  have hm := Nat.mul_le_mul_right d hb
  simp only [Nat.mul_add,←Nat.mul_assoc] at hl hu
  rw [Nat.add_mul] at hm
  rw [hp,hq,Nat.add_mul,Nat.add_mul]
  omega

theorem whole (lo : 5*q≤3*p) (hi : p≤2*q) (ha : 6*p≤8*q+a)
    (hc : 10*p≤13*q+C) (s : State) (T n : Nat) :
    p*gain s T n≤q*n+a*marks s T n+C :=
  mix lo hi ha (by omega) (Wake.all s T n) (Tiller.all s T n)

theorem positive (lo : 5*q≤3*p) (hi : p≤2*q) (ha : 6*p≤8*q+a)
    (hc : 9*p≤12*q+C) (ht : 0<T) (s : State) (n : Nat) :
    p*gain s T n≤q*n+a*marks s T n+C :=
  mix lo hi ha (by omega) (Wake.positive s ht n) (Tiller.positive ht s n)

theorem regular (lo : 5*q≤3*p) (hi : p≤2*q) (ha : 6*p≤8*q+a)
    (hc : 6*p≤8*q+C) (ht : 3≤T) (h : Tiller.Regular s T n) :
    p*gain s T n≤q*n+a*marks s T n+C :=
  mix lo hi ha (by omega)
    (Windward.quiet ht (fun i hx hy he => he.2.2 (h i hx hy he.2.1)))
    (Tiller.regular ht h)

theorem board (lo : 5*q≤3*p) (hi : p≤2*q) (ha : 6*p≤8*q+a)
    (hc : 10*p≤13*q+C) : Spiral.Price q p a C := by
  intro f _ n
  have h := whole lo hi ha hc f.toState 0 n
  rw [Tiller.from_zero] at h
  have he : ∀ z, f.toState.board z=true → z∈f.black := fun _ h => of_decide_eq_true h
  have := Nat.mul_le_mul_left a (mark_bound he 0 n)
  omega

#print axioms mix
#print axioms whole
#print axioms positive
#print axioms regular
#print axioms board
end LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
