import SlabCore
import SlabLedger

/-!
# Slab-local crossing estimate for arbitrary width

The height and cost are explicit functions of W and m. They depend
on neither the board, the observation time, nor the rest of the path.
No position outside these H rows contributes to either count.
-/

namespace LangtonsAnt.Mouth.Local
noncomputable section

variable {X Y : Int} {s : State} {n W H m k K : Nat}

def depth (W : Nat) := (W-4)/2

def factor (W m : Nat) := 44*(m*(max 1 (W-5)*m))

def radius (W m : Nat) := m + span (depth W) (factor W m) + 1

def cost (W m : Nat) := scale (depth W) (factor W m)

theorem factor_lower (W m : Nat) : 44*(m*m) ≤ factor W m := by
  unfold factor
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))

theorem cost_lower (W : Nat) (hm : 0<m) : 1408*(m*m) ≤ cost W m := by
  have := Nat.le_mul_of_pos_right m hm
  have := factor_lower W m
  unfold cost
  have := scale_le (depth W) (k:=factor W m) (by omega)
  omega

theorem radius_le (W : Nat) (hm : 0<m) : radius W m ≤ cost W m := by
  have := Nat.le_mul_of_pos_right m hm
  have := factor_lower W m
  have := span_le (depth W) (k:=factor W m) (by omega)
  unfold radius cost
  omega

theorem price (hm : 0<m) (hh : radius W m ≤ H) (hK : leaks X Y W H s n ≤ K) :
    44*(m*leaks (X+↑((W-5)/2)) Y 5 m s n) ≤
      44*(m*K) + (slab Y H s n + cost W m*(K+1)) := by
  let P := max 1 (W-5)
  have hp : 0<P := by unfold P; omega
  have h₀ : 0<factor W m := by
    have := factor_lower W m
    have := Nat.mul_pos hm hm
    omega
  have h₁ := core (L:=(W-5)/2) (R:=depth W) (d:=depth W) (m:=m)
    hK h₀ (by unfold radius at hh; omega) (by unfold depth; omega)
    (Nat.le_refl _) (by unfold depth; omega)
  have h₂ := Nat.mul_le_mul_right (m*(slab Y H s n + cost W m*(K+1)))
    (show (W-5)/2+depth W≤P by unfold P depth; omega)
  have he (u : Nat) : (P*m)*(44*(m*u))=factor W m*u := by
    unfold factor P
    ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hm)
  rw [Nat.mul_add,he,he,Nat.mul_assoc P m]
  unfold cost at *
  omega

theorem estimate (hm : 0<m) (hh : radius W m ≤ H) (hK : leaks X Y W H s n ≤ K) :
    (2*m+5)*crossings Y s n + 5*crossings (Y+m+1) s n ≤
      6*slab Y H s n + 12*(m*m)+16*m+5+44*(m*K)+cost W m*(K+1) := by
  have := price hm hh hK
  have := slab_mono Y s n (d:=m+1) (H:=H) (by unfold radius at hh; omega)
  have := average (X+↑((W-5)/2)) Y m s n
  omega

theorem pressure_plus (hm : 0<m) (hh : radius W m ≤ H) (hK : leaks X Y W H s n ≤ K) :
    m*(crossings Y s n + 1) ≤ 3*slab Y H s n + cost W m*(K+1) := by
  have ht := estimate hm hh hK
  rw [Nat.add_mul,Nat.mul_assoc] at ht
  have h₀ := cost_lower W hm
  have h₁ := Nat.le_mul_of_pos_right m hm
  have h₂ := Nat.mul_le_mul_right K (show 44*m≤cost W m by omega)
  rw [Nat.mul_assoc] at h₂
  rw [Nat.mul_succ (cost W m)] at ht ⊢
  rw [Nat.mul_succ]
  omega

theorem pressure (hm : 0<m) (hh : radius W m ≤ H) (hK : leaks X Y W H s n ≤ K) :
    m*crossings Y s n ≤ 3*slab Y H s n + cost W m*(K+1) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (pressure_plus hm hh hK)

/-- If the local exterior burden is sufficiently small, the fraction
of all slab visits attributable to crossings is at most 1/k. -/
theorem sparse (hk : 0<k) (hh : radius W (4*k) ≤ H)
    (h : cost W (4*k) * (leaks X Y W H s n + 1) ≤ slab Y H s n) :
    k * crossings Y s n ≤ slab Y H s n := by
  have he := pressure (by omega) hh (Nat.le_refl (leaks X Y W H s n))
  rw [Nat.mul_assoc] at he
  omega

end
end LangtonsAnt.Mouth.Local
