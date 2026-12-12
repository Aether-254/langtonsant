import AxialRectangle
import ReturnRows

/-!
# Averaging horizontal visit currents

A finite estimate with no assumptions on the board: for visit counts V
in any n-step window, k V(p) is at most n+C if the 4k cells immediately
north and extending east satisfy 32k²(V(q)+4) ≤ n+C. The key point is
that the error in horizontal port propagation is additive. An endpoint
with few visits can be found by averaging in the row of p itself.
-/
namespace LangtonsAnt.Returns
open DiagonalStrip AxialCurrent

def visits (s : State) (p : Point) (n : Nat) := (visitTimes s p n).length

theorem visits_le (s : State) (p : Point) (n : Nat) : visits s p n ≤ n := by
  unfold visits visitTimes
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem visits_step (s : State) (p : Point) (n : Nat) :
    visits s p (n+1) = visits s p n + if (run s n).pos = p then 1 else 0 := by
  by_cases hp : (run s n).pos = p <;> simp [visits,visitTimes,List.range_succ,hp]

def rowVisits (s : State) (p : Point) (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => rowVisits s p n d + visits s (p.1+d,p.2) n

private theorem row_step_count (s : State) (p : Point) (n d : Nat) :
    rowVisits s p (n+1) d = rowVisits s p n d +
      if p.1 ≤ (run s n).pos.1 ∧ (run s n).pos.1 < p.1+d ∧ (run s n).pos.2 = p.2
        then 1 else 0 := by
  induction d with
  | zero => simp [rowVisits];omega
  | succ d ih =>
    rw [rowVisits,rowVisits,visits_step,ih]
    simp only [Prod.ext_iff]
    split <;> split <;> split <;> omega

theorem row_budget (s : State) (p : Point) (n d : Nat) : rowVisits s p n d ≤ n := by
  induction n with
  | zero =>
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => simpa [rowVisits,visits,visitTimes] using ih
  | succ n ih => rw [row_step_count];split <;> omega

theorem light_endpoint (s : State) (p : Point) (n d : Nat) (hd : 0 < d) :
    ∃ i : Nat, i < d ∧ d * visits s (p.1+i,p.2) n ≤ n := by
  apply Classical.byContradiction
  intro h
  have floor (m : Nat) (hm : m ≤ d) : m*(n+1) ≤ d*rowVisits s p n m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ := ih (by omega)
      have h₂ : n < d*visits s (p.1+m,p.2) n :=
        Nat.lt_of_not_le (fun he => h ⟨m,by omega,he⟩)
      rw [Nat.succ_mul,rowVisits,Nat.mul_add d]
      omega
  have hl := Nat.le_of_mul_le_mul_left (floor d (Nat.le_refl _)) hd
  have hh := row_budget s p n d
  omega

theorem averaged_current_sharp (s : State) (p : Point) (n k C : Nat)
    (h : ∀ i : Nat, i < 4*k → 32*(k*k) * (visits s (p.1+i,p.2+1) n + 4) ≤ n+C) :
    2*(k*visits s p n) ≤ 2*n+C := by
  by_cases hk : k = 0
  · simp [hk]
  let D := 32*(k*k)
  let B := (n+C)/D
  have hd : 0 < D := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨i,hi,hv⟩ := light_endpoint s p n (4*k) (by omega)
  let K := visits s (p.1+i,p.2) n
  have hh := row_bound (s := s) (p := p) (d := i) (n := n) (K := K) (B := B)
    (Nat.le_refl _) (by
      intro x hx hx'
      have hx1 := h (x-p.1).toNat (by omega)
      rw [show p.1+↑(x-p.1).toNat=x by omega] at hx1
      exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hx1))
  have ha := (port_axes s p n).1
  change _ = visits s p n at ha
  have hb := Nat.mul_le_mul_right (2*B) (Nat.le_of_lt hi)
  have hm : visits s p n ≤ 2*K + 16*(k*B) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm k 2] at hb
    omega
  have hs := Nat.mul_le_mul_left (2*k) hm
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm k 2,
    Nat.mul_assoc,Nat.mul_left_comm k 16] at hs
  have he : 4*(k*K) ≤ n := by rw [← Nat.mul_assoc];exact hv
  have ht : 32*(k*(k*B)) ≤ n+C := by
    rw [← Nat.mul_assoc k k,← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  omega

theorem averaged_current (s : State) (p : Point) (n k C : Nat)
    (h : ∀ i : Nat, i < 4*k → 32*(k*k) * (visits s (p.1+i,p.2+1) n + 4) ≤ n+C) :
    k*visits s p n ≤ n+C := by
  have := averaged_current_sharp s p n k C h
  omega

end LangtonsAnt.Returns
