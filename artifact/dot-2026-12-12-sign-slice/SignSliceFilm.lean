import SignSliceMetric

/-!
# Executable reconstruction of all distinct-site window sizes

Only positive k are observed. For unobserved lengths the last 0/1
increment equals the increment of the shorter shifted window. The
recurrence uses no subtraction and needs no ant state as input after
the bits are given. It is a correctness statement, not a runtime bound.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

abbrev Film := Nat → Nat → Bool

def odd (x : Nat) : Bool := decide (x%2=1)

def film (s : State) : Film := fun a k => odd (size s a (4*k+1))

def decode (F : Film) (a : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | d+2 =>
    let left := decode F a (d+1)
    if (d+2)%4=1 then
      if odd left=F a ((d+2)/4) then left else left+1
    else
      if decode F (a+1) (d+1)=decode F (a+1) d then left else left+1

theorem odd_iff {x y : Nat} : odd x=odd y ↔ x%2=y%2 := by
  by_cases hx : x%2=1 <;> by_cases hy : y%2=1 <;> simp [odd,hx,hy] <;> omega

theorem add_bit {x y : Nat} (h : y=x ∨ y=x+1) :
    (if odd x=odd y then x else x+1)=y := by
  split
  · rename_i he
    have := odd_iff.mp he
    omega
  rename_i he
  rcases h with hx|hx
  · rw [hx] at he
    exact False.elim (he rfl)
  exact hx.symm

theorem reconstruct (s : State) (a n : Nat) : decode (film s) a n = size s a n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => exact (singleton s a).symm
    | d+2 =>
      rw [decode]
      simp only [ih (d+1) (by omega),ih d (by omega)]
      by_cases hr : (d+2)%4=1
      · rw [ite_eq_left hr]
        have ht : film s a ((d+2)/4)=odd (size s a (d+2)) := by
          unfold film
          rw [show 4*((d+2)/4)+1=d+2 by omega]
        rw [ht]
        exact add_bit (step_options s a (d+1))
      rw [ite_eq_right hr]
      have := zero_turn s a hr
      have := step_options s (a+1) d
      split <;> omega

def Matches (F : Film) (P : Nat) :=
  ∀ k, 0<k → ∃ B, ∀ i, B≤i → F i k=F (i+P) k

def Catches (F : Film) (a : Nat) :=
  ∀ d, 0<d → ∀ B, ∃ n, B≤n ∧
    ∀ T, ∃ b, T≤b ∧ d*decode F b n ≤ d*decode F a n+n

theorem matches_iff : Matches (film s) P ↔ Stable s P := by
  rw [scan]
  unfold Matches Scan Check film
  simp only [odd_iff]

theorem catches : Catches (film s) a ↔ Follows s a := by
  unfold Catches Follows
  simp only [reconstruct]

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
