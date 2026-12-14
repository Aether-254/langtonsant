import AxialCurrent

/-!
# Squaring local time along a single row

No width or support hypothesis is used. Endpoint corrections for two
vertical edges and the intervening horizontal edge share the same two
heads. A one-sided slope bound suffices: sum the differences of squares
toward the east. Thus large occupation at one site forces either a
large row total or a nearby-row peak.
-/
namespace LangtonsAnt.Occupation
open DiagonalStrip AxialCurrent

abbrev hits (s : State) (x y : Int) (n : Nat) := (visitTimes s (x,y) n).length

private theorem initial (s : State) (x y : Int) :
    incoming (x,y) .east s + incoming (x,y) .north s + incoming (x+1,y) .north s ≤ 1 := by
  cases h : s.dir <;> simp [incoming,opp,h,Prod.ext_iff] <;>
    first | omega | (split <;> omega) | (split <;> split <;> omega)

private theorem final (s : State) (x y : Int) :
    incoming (x+1,y) .west s + incoming (x,y+1) .south s +
      incoming (x+1,y+1) .south s ≤ 1 := by
  cases h : s.dir <;> simp [incoming,opp,h,Prod.ext_iff] <;>
    first | omega | (split <;> omega) | (split <;> split <;> omega)

theorem slope (s : State) (x y : Int) (n : Nat) :
    hits s x y n ≤ hits s (x+1) y n + 2 * (hits s x (y+1) n + hits s (x+1) (y+1) n) + 6 := by
  have h₀ := initial s x y
  have h₁ := final (run s n) x y
  have h₂ := port_balance s (x,y) .east n
  have h₃ := port_balance s (x,y) .north n
  have h₄ := port_balance s (x+1,y) .north n
  simp only [move,opp] at h₂ h₃ h₄
  have he := (port_axes s (x,y) n).1
  have hw := (port_axes s (x+1,y) n).1
  have hn := (port_axes s (x,y+1) n).2
  have ht := (port_axes s (x+1,y+1) n).2
  have h₅ := west_le_east s (x,y) n
  have h₆ := west_le_east s (x+1,y) n
  unfold hits
  omega

def eastMass (s : State) (x y : Int) : Nat → Nat
  | 0 => 0
  | n+1 => eastMass s x y n +
    if x ≤ (run s n).pos.1 ∧ (run s n).pos.2 = y then 1 else 0

theorem eastMass_le (s : State) (x y : Int) (n : Nat) : eastMass s x y n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [eastMass];split <;> omega

theorem mass_step (s : State) (x y : Int) (n : Nat) :
    hits s x y n + eastMass s (x+1) y n = eastMass s x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : hits s x y (n+1) = hits s x y n +
        (if (run s n).pos = (x,y) then 1 else 0) := by
      by_cases hp : (run s n).pos = (x,y) <;> simp [hits,visitTimes,List.range_succ,hp]
    rw [hh,eastMass,eastMass]
    simp only [Prod.ext_iff]
    split <;> split <;> split <;> omega

private theorem increment {a b d : Nat} (h : a ≤ b+d) :
    a*a ≤ b*b + 2*d*a := by
  by_cases he : b ≤ a
  · have hx := Nat.mul_le_mul_right a h
    have hy := Nat.mul_le_mul_left b h
    have hz := Nat.mul_le_mul_left d he
    rw [Nat.add_mul] at hx
    rw [Nat.mul_add,Nat.mul_comm b d] at hy
    rw [Nat.mul_assoc,Nat.two_mul]
    omega
  · exact Nat.le_trans (Nat.mul_le_mul (by omega : a ≤ b) (by omega : a ≤ b))
      (Nat.le_add_right _ _)

theorem telescope (f g : Int → Nat) (d : Nat)
    (mass : ∀ x, f x + g (x+1) = g x) (rise : ∀ x, f x ≤ f (x+1)+d)
    (x : Int) : f x * f x ≤ 2*d*g x := by
  suffices ∀ N : Nat, ∀ z, g z ≤ N → f z * f z ≤ 2*d*g z from this _ x (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
    intro z hz
    have := mass z
    rw [show f z = 0 by omega,Nat.zero_mul]
    exact Nat.zero_le _
  | succ N ih =>
    intro z hz
    by_cases he : f z = 0
    · rw [he,Nat.zero_mul];exact Nat.zero_le _
    have hm := mass z
    have hs := ih (z+1) (by omega)
    have hi := increment (rise z)
    rw [← hm,Nat.mul_add]
    omega

theorem row_square {s : State} {n A : Nat} {y : Int}
    (h : ∀ z, hits s z (y+1) n ≤ A) (x : Int) :
    hits s x y n * hits s x y n ≤ (8*A+12) * eastMass s x y n := by
  have hh := telescope (fun z => hits s z y n) (fun z => eastMass s z y n)
    (4*A+6) (fun z => mass_step s z y n) (fun z => by
      have hs := slope s z y n
      have := h z
      have := h (z+1)
      omega) x
  rw [show 2*(4*A+6)=8*A+12 by omega] at hh
  exact hh

end LangtonsAnt.Occupation
