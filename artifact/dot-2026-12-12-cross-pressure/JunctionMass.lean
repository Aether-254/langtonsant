import JunctionPressure

/-!
# Moving finite sets cannot capture a positive share in a sparse-leak cross

For each observation window use its own cross placement and any
finite list of targets. The number of listed sites must be bounded
uniformly only for the asymptotic statement.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth (tally tally_le tally_empty visits_eq)
noncomputable section

def load (A : List Point) := tally (fun p => p∈A)

variable {s : State} {n W k r u v a : Nat} {X Y : Int} {A : List Point}

theorem add_up (h : ∀ p, a*visits s n p+v ≤ u) (A : List Point) :
    a*load A s n + v*A.length ≤ u*A.length := by
  induction A with
  | nil =>
    have ht : load [] s n=0 := tally_empty (by simp) _ _
    rw [ht];simp
  | cons p A ih =>
    have ht : load (p::A) s n ≤ tally (fun q => q=p) s n + load A s n :=
      tally_le (fun _ => List.mem_cons.mp) _ _
    rw [←visits_eq] at ht
    have hh := Nat.mul_le_mul_left a ht
    rw [Nat.mul_add] at hh
    have hp := h p
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ]
    unfold visits at hp
    omega

theorem mass (X Y : Int) (W : Nat) (s : State) (n : Nat)
    (hk : 0<k) (hr : 0<r) (ha : A.length≤r) :
    3*(k*(load A s n+8*A.length)) ≤ 2*n + price W (k*r)*(leaks X Y W s n+1) := by
  have hp := Nat.mul_pos hk hr
  have hh := add_up (s:=s) (n:=n) (a:=3*(k*r)) (v:=3*(k*r)*8)
    (u:=2*n+price W (k*r)*(leaks X Y W s n+1)) (fun p => by
      have h := comparison s n p X Y W hp
      rw [←Nat.mul_assoc,Nat.mul_add] at h
      exact h) A
  rw [Nat.mul_assoc _ 8,←Nat.mul_add] at hh
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [show 3*(k*(load A s n+8*A.length))*r=3*(k*r)*(load A s n+8*A.length) by ac_rfl]
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ ha)

theorem mass_forced (X Y : Int) (W : Nat) (hk : 0<k) (hr : 0<r) (ha : A.length≤r)
    (hh : n ≤ k*load A s n) :
    n+24*k*A.length ≤ price W (k*r)*(leaks X Y W s n+1) := by
  have ht := mass X Y W s n hk hr ha
  rw [Nat.mul_add k,Nat.mul_left_comm k 8] at ht
  rw [Nat.mul_assoc 24]
  omega

theorem dispersed (W r k : Nat) (s : Nat → State) (N : Nat → Nat) (X Y : Nat → Int)
    (long : ∀ m, ∃ i, ∀ j≥i, m ≤ N j)
    (rare : ∀ m, ∃ i, ∀ j≥i, m*leaks (X j) (Y j) W (s j) (N j) ≤ N j) :
    ∃ i, ∀ j≥i, ∀ A : List Point, A.length≤r → k*load A (s j) (N j) ≤ N j := by
  let P := price W ((k+1)*(r+1))
  obtain ⟨i₁,h₁⟩ := long (2*P)
  obtain ⟨i₂,h₂⟩ := rare (2*P)
  refine ⟨max i₁ i₂,?_⟩
  intro j hj A ha
  have ht := mass (X j) (Y j) W (s j) (N j) (Nat.succ_pos k) (Nat.succ_pos r)
    (Nat.le_trans ha (Nat.le_succ _))
  have he : P*(leaks (X j) (Y j) W (s j) (N j)+1) ≤ N j := by
    have hu := h₁ j (by omega)
    have hv := h₂ j (by omega)
    rw [Nat.mul_assoc] at hv
    rw [Nat.mul_succ];omega
  unfold P at he
  have hs := Nat.le_trans ht (Nat.add_le_add_left he _)
  rw [Nat.succ_mul k,Nat.mul_add k] at hs
  omega

end
end LangtonsAnt.RangePower.Junction
