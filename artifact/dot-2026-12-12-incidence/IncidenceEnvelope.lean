import IncidenceFlux

/-!
# A sub-threefold cut envelope

F(k) is inward flux at depth k, D(k) cumulative valley count through k.
The scalar reserve 4D(k) + 2F(k) + F(k+1) + [1 or 2]m controls F(k+2).
It grows by at most F(k) + F(k+2) + [k even]m at the next cut.
-/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j k m : Nat} {w : Nat → Bool}

def start (t : Bool) (P : Nat) (w : Nat → Bool) := orient t (wall t P w)

def collected (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) :=
  counted P (dips t w (start t P w + k))

def deposit (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) :=
  counted P (dip t w (start t P w + k))

theorem start_add (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) :
    flow t P w (orient t (start t P w + k)) = wallFlow t P w k := by
  unfold wallFlow
  congr 1
  cases t <;> simp [start, orient, sgn] <;> omega

theorem start_odd (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    start t P w % 2 = 1 := (orient_parity t _).trans (wall_odd t h hv)

theorem start_min (t : Bool) (hi : i < P) : start t P w ≤ level t w i := by
  cases t
  · exact botLayer_le_layer hi
  · exact Int.neg_le_neg (layer_le_topLayer hi)

theorem collected_zero (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    collected t P w 0 = 0 := by
  unfold collected
  rw [counted_tot]
  suffices tot P (fun i => hit (dips t w (start t P w + (↑(0 : Nat) : Int)) i)) =
      tot P (fun _ => 0) by rw [this, tot_const, Nat.mul_zero]
  apply tot_eq
  intro i hi
  have ha := level_ray true t h hv hi
  have hb := start_min (w := w) t (ray_lt true hi)
  cases hd : dips t w (start t P w + (↑(0 : Nat) : Int)) i
  · rfl
  · simp only [dips, through, valley, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := hd.1.2
    have := hd.2
    omega

theorem collected_step (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) :
    collected t P w (k+1) = collected t P w k + deposit t P w (k+1) := by
  simpa [collected, deposit, dips, dip, Int.add_assoc] using
    through_succ P t w (start t P w + k) (valley t w)

theorem wall_incidence (t : Bool) (k : Nat) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    wallFlow t P w k ≤ collected t P w k + 2 * deposit t P w (k+1) + deposit t P w (k+2) := by
  have hq := incidence_flux t (start t P w + k) h hv
  rw [start_add] at hq
  simpa [collected, deposit, dips, dip, Int.add_assoc] using hq

theorem wall_pressure (t : Bool) (k : Nat) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    wallFlow t P w (k+1) + 4 * deposit t P w (k+1) ≤
      3 * wallFlow t P w k + (if k%2 = 1 then m else 0) := by
  have hq := pressure t (start t P w + k) h hm hd
  have hs := start_odd t h (by rw [hd, layer_diagDrift])
  have he : (start t P w + k + 1)%2 = 1 ↔ k%2 = 1 := by omega
  simp only [he] at hq
  rw [start_add t P w k,
    show start t P w + k + 1 = start t P w + ((k+1 : Nat) : Int) by omega,
    start_add] at hq
  exact hq

def reserve (t : Bool) (m P : Nat) (w : Nat → Bool) (k : Nat) :=
  4 * collected t P w k + 2 * wallFlow t P w k + wallFlow t P w (k+1) +
    (if k%2 = 0 then m else 2*m)

theorem reserve_controls (t : Bool) (k : Nat) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    wallFlow t P w (k+2) ≤ reserve t m P w k := by
  have ha := wall_incidence t k h (by rw [hd, layer_diagDrift])
  have hb := wall_pressure t k h hm hd
  have hc := wall_pressure t (k+1) h hm hd
  rw [show k+1+1 = k+2 from rfl] at hc
  unfold reserve
  split at hb <;> split at hc <;> split <;> omega

theorem reserve_step (t : Bool) (k : Nat) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    reserve t m P w (k+1) ≤ reserve t m P w k + wallFlow t P w k +
      wallFlow t P w (k+2) + (if k%2 = 0 then m else 0) := by
  have hb := wall_pressure t k h hm hd
  unfold reserve
  rw [collected_step, show k+1+1 = k+2 from rfl]
  split at hb <;> split <;> split <;> omega

/-- `1,3,6,14,31,69,152,336,741,...`; the homogeneous polynomial is
`X^3 - 2X^2 - 1`, replacing threefold propagation in every layer. -/
def cap : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | k+3 => 2 * cap (k+2) + cap k + (if k%2 = 0 then 1 else 0)

theorem bounds (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (k : Nat) :
    wallFlow t P w k ≤ cap k * m ∧ wallFlow t P w (k+1) ≤ cap (k+1) * m ∧
    reserve t m P w k ≤ cap (k+2) * m := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  induction k with
  | zero =>
    have ha := wall_le_m t h hm hd
    rw [← wallFlow_zero t h hv] at ha
    have hb := wall_pressure t 0 h hm hd
    simp only [reserve, collected_zero t h hv, cap, Nat.zero_mod, ite_true,
      Nat.reduceEqDiff, ite_false] at hb ⊢
    omega
  | succ k ih =>
    have hz := Nat.le_trans (reserve_controls t k h hm hd) ih.2.2
    refine ⟨ih.2.1, hz, ?_⟩
    have hs := reserve_step t k h hm hd
    change _ ≤ cap (k+3) * m
    rw [cap, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    have ha := ih.1
    have hb := ih.2.2
    split <;> split at hs <;> omega

theorem flow_cap (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (k : Nat) :
    wallFlow t P w k ≤ cap k * m := (bounds t h hm hd k).1

end LangtonsAnt.S120.Incidence
