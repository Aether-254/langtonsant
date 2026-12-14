import ProfileSums

/-!
# Capped lengths of horizontal components

At level a, mark each of the first R sites of each high run.
Deleting a site can never unmark a site that survives.
-/

namespace LangtonsAnt.RangePower.Profile
noncomputable section
open scoped Classical

def high (u : Int → Nat) (a : Nat) (x : Int) := if a ≤ u x then 1 else 0

def first (R : Nat) (u : Int → Nat) (a : Nat) (x : Int) :=
  if a ≤ u x ∧ (∃ z : Int, x-R ≤ z ∧ z < x ∧ u z < a) then 1 else 0

variable {u v : Int → Nat} {a R n : Nat} {l x : Int}

theorem first_le (R : Nat) (u : Int → Nat) (a : Nat) (x : Int) :
    first R u a x ≤ 1 := by unfold first;split <;> omega

theorem first_survives (hd : ∀ z, v z ≤ u z) (hh : a ≤ v x) (R : Nat) :
    first R u a x ≤ first R v a x := by
  unfold first
  split
  · rename_i h
    obtain ⟨z,hz,hi,hc⟩ := h.2
    have hv := hd z
    rw [ite_eq_left ⟨hh,z,hz,hi,by omega⟩]
    omega
  · omega

theorem first_cold (hc : u x < a) (R : Nat) : first R u a x = 0 := by
  unfold first;rw [ite_eq_right (fun hh => by have := hh.1;omega)]

theorem first_full (R : Nat) (hf : ∀ x : Int, l ≤ x → x < l+n → a ≤ u x) :
    line l n (first R u a) ≤ R := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have hp := ih (fun x hx he => hf x hx (by omega))
    rw [line]
    by_cases hn : n < R
    · have hu := line_mono (l:=l) (n:=n) (g:=fun _ => 1)
        (fun x _ _ => first_le R u a x)
      rw [line_const,Nat.mul_one] at hu
      have := first_le R u a (l+n)
      omega
    · have he : first R u a (l+n) = 0 := by
        unfold first
        apply ite_eq_right
        rintro ⟨_,z,hz,hi,hc⟩
        have := hf z (by omega) (by omega)
        omega
      rw [he];exact hp

private theorem saturated (hl : u (l-1) < a)
    (hh : a ≤ u (l+n)) (hz : first R u a (l+n) = 0) :
    R ≤ line l n (high u a) := by
  have hn : ∀ z : Int, l+n-R ≤ z → z < l+n → a ≤ u z := by
    intro z hz₁ hz₂
    apply Nat.le_of_not_gt
    intro hc
    unfold first at hz
    rw [ite_eq_left ⟨hh,z,hz₁,hz₂,hc⟩] at hz
    contradiction
  have hR : l ≤ l+n-R := by
    apply Int.le_of_not_gt
    intro he
    have := hn (l-1) (by omega) (by omega)
    omega
  apply line_low (p:=l+n-R) _ hR (by omega)
  intro x hx he
  rw [high,ite_eq_left (hn x hx (by omega))];omega

theorem first_lower (R n : Nat) (hl : u (l-1)<a) :
    min R (line l n (high u a)) ≤ line l n (first R u a) := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [line,line]
    by_cases hc : a ≤ u (l+n)
    · rw [high,ite_eq_left hc]
      by_cases hz : first R u a (l+n)=0
      · have := saturated hl hc hz
        omega
      · omega
    · rw [high,ite_eq_right hc]
      omega

def factor (k : Nat) := 4^(k+1)

def width : Nat → Nat
  | 0 => 1
  | k+1 => factor k * width k

def cap (k : Nat) := 2^k * width k

def credit : Nat → (Int → Nat) → Nat → Int → Nat
  | 0, u, a, x => first 1 u a x
  | k+1, u, a, x => factor k * credit k u a x + 2^k * first (width (k+1)) u a x

theorem width_pos (k : Nat) : 0 < width k := by
  induction k with
  | zero => decide
  | succ k ih => rw [width];exact Nat.mul_pos (Nat.pow_pos (by decide)) ih

theorem width_mono (k : Nat) : width k ≤ width (k+1) := by
  rw [width]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem cap_step (k : Nat) :
    factor k * cap k + 2^k * width (k+1) = cap (k+1) := by
  unfold cap
  rw [width,Nat.pow_succ,Nat.mul_left_comm (factor k),Nat.mul_assoc,
    Nat.mul_left_comm (2^k) 2]
  omega

theorem cap_split (k : Nat) : factor k * (cap k + cap k) = cap (k+1) := by
  rw [Nat.mul_add,← cap_step]
  unfold cap
  rw [width,Nat.mul_left_comm (factor k)]

theorem credit_cold (hc : u x < a) (k : Nat) : credit k u a x = 0 := by
  induction k with
  | zero => exact first_cold hc _
  | succ k ih => simp [credit,ih,first_cold hc]

theorem credit_line (l : Int) (n k : Nat) (u : Int → Nat) (a : Nat) :
    line l n (credit (k+1) u a) = factor k * line l n (credit k u a) +
      2^k * line l n (first (width (k+1)) u a) := by
  change line l n (fun x => factor k * credit k u a x +
    2^k * first (width (k+1)) u a x) = _
  rw [line_add,line_mul,line_mul]

theorem credit_full (k : Nat) (hf : ∀ x : Int, l ≤ x → x < l+n → a ≤ u x) :
    line l n (credit k u a) ≤ cap k := by
  induction k with
  | zero => exact first_full 1 hf
  | succ k ih =>
    rw [credit_line,← cap_step]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (first_full _ hf))

theorem credit_large (k : Nat) (hl : u (l-1)<a) (hh : width k ≤ line l n (high u a)) :
    cap k ≤ line l n (credit k u a) := by
  induction k with
  | zero =>
    have he := first_lower (width 0) n hl
    rw [Nat.min_eq_left hh] at he
    exact he
  | succ k ih =>
    have he := first_lower (width (k+1)) n hl
    rw [Nat.min_eq_left hh] at he
    rw [credit_line,← cap_step]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (Nat.le_trans (width_mono k) hh)))
      (Nat.mul_le_mul_left _ he)

end
end LangtonsAnt.RangePower.Profile
