import BasinTierCash

/-!
# Endpoint accounting

Measure positive displacement d. Charge the starting column one
query, and the d−1 interior columns three each. Add two for the
columns at least three steps from the endpoint, then R for the
columns at least nine steps from that endpoint. The terminal
position itself is never counted. Natural subtraction handles all
short distances, including zero.
-/
namespace LangtonsAnt.Basin.Tier
open Spray

def part (L : List Point) (X : Int) (n : Nat) :=
  (L.filter fun p => decide (X≤p.1 ∧ p.1<X+n)).length

def plan (d R k : Nat) :=
  min 1 k+3*(k-1)+2*min (d-3) (k-1)+R*min (d-9) (k-1)

def fee (d R k : Nat) :=
  if k=0 then 1 else if k+9≤d then 5+R else if k+3≤d then 5 else 3

def total (d R : Nat) := min 1 d+3*(d-1)+2*(d-3)+R*(d-9)

theorem next (L : List Point) (X : Int) (n : Nat) :
    part L X (n+1)=part L X n+bill L (X+n) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold part bill at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem plan_add (d R k : Nat) : plan d R (k+1)=plan d R k+fee d R k := by
  by_cases h : k=0
  · simp [h,fee,plan]
  unfold plan fee
  rw [ite_eq_right h]
  by_cases h9 : k+9≤d
  · have he : min (d-9) (k+1-1)=min (d-9) (k-1)+1 := by omega
    rw [he,Nat.mul_succ,ite_eq_left h9]
    omega
  · have he : min (d-9) (k+1-1)=min (d-9) (k-1) := by omega
    rw [he,ite_eq_right h9]
    split <;> omega

theorem complete (d R : Nat) : plan d R d=total d R := by
  unfold plan total
  rw [Nat.min_eq_left (by omega : d-3≤d-1),Nat.min_eq_left (by omega : d-9≤d-1)]

theorem tally (L : List Point) (X : Int) (d R : Nat) (q : Nat → Nat) (hend : q d=0)
    (h : ∀ k, k<d → fee d R k+q k≤bill L (X+k)+q (k+1)) :
    total d R≤L.length := by
  have hh (k : Nat) (hk : k≤d) : plan d R k≤part L X k + q k := by
    induction k with
    | zero => simp [plan]
    | succ k ih =>
      have hp := ih (by omega)
      have hr := h k hk
      rw [plan_add,next]
      omega
  have := hh d (Nat.le_refl _)
  rw [complete,hend,Nat.add_zero] at this
  exact Nat.le_trans this (List.length_filter_le _ _)

variable {s : State} {L D : List Point} {N : Nat}

theorem endpoints (hL : Covers s N L) (hD : Drawn s N D) :
    total ((run s N).pos.1-s.pos.1).toNat 1≤L.length+16*D.length := by
  rw [←fund_size L D 1]
  let d := ((run s N).pos.1-s.pos.1).toNat
  apply tally _ s.pos.1 _ _ (fun _ => 0) rfl
  intro k hk
  simp only [Nat.add_zero]
  change fee d 1 k≤_
  unfold d fee at *
  split
  · rename_i h0
    rw [h0,Int.natCast_zero,Int.add_zero]
    exact base hL D 1 (by omega)
  · split
    · exact full hL hD (by omega) (by omega)
    · have hh := pay hL hD 1 (X:=s.pos.1+k) (by omega)
      split
      · exact hh.2 (by omega)
      · exact hh.1 (by omega)

theorem linear (hL : Covers s N L) (hD : Drawn s N D) :
    6*((run s N).pos.1-s.pos.1).toNat≤L.length+16*D.length+17 := by
  have h := endpoints hL hD
  unfold total at h;omega

end LangtonsAnt.Basin.Tier
