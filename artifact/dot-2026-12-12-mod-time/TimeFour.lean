import TimeRing

/-!
# Time outside a seven-residue band

Removing the chosen residue and three neighbors on each side leaves
disconnected four-column components. A consecutive run avoiding the
band must fit one of them and obey the four-column affine estimate.
-/

namespace LangtonsAnt.Picket.Time
open Mouth (tally tally_end)
open Mouth.Pocket.Ten (trace rangeSize unit_step)

noncomputable section

variable {s : State} {n : Nat} {xs : List Point}

private theorem four_columns {j : Int} (hz : tally (Ring j 3) s n=0) (hn : 0<n) :
    ∃ X : Int, ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 := by
  have h : ∀ i, i<n → 4≤((trace s i).1-j)%11 ∧ ((trace s i).1-j)%11≤7 := by
    intro i hi
    have hh := witness hz i hi
    unfold Ring at hh
    omega
  let X := (trace s 0).1-((trace s 0).1-j)%11+4
  have hx : (X-j)%11=4 := by unfold X;omega
  refine ⟨X,?_⟩
  intro i hi
  change X≤(trace s i).1 ∧ (trace s i).1≤X+3
  induction i with
  | zero =>
    have := h 0 hn
    unfold X
    omega
  | succ i ih =>
    have := ih (by omega)
    have := h (i+1) hi
    have hm := unit_step s i
    unfold Mouth.Pocket.Ten.Track.UnitMove at hm
    omega

theorem outer_visit (hc : Covers s n xs) (j : Int) (hn : 30*xs.length+27≤n) :
    0<tally (Ring j 3) s (30*xs.length+27) := by
  apply Nat.lt_of_not_ge
  intro h
  have hz : tally (Ring j 3) s (30*xs.length+27)=0 := by omega
  obtain ⟨X,hX⟩ := four_columns hz (by omega)
  have := StripFour.initial_black_budget (cells:=xs) hX (fun i hi _ => hc i (by omega))
  omega

private theorem append (F : Point → Prop) (s : State) (k m : Nat) :
    tally F s (k+m) = tally F s k + tally F (run s k) m := by
  induction m with
  | zero =>
    have hz : tally F (run s k) 0=0 := rfl
    rw [hz,Nat.add_zero,Nat.add_zero]
  | succ m ih =>
    rw [←Nat.add_assoc,tally_end,tally_end F (run s k),ih,run_add,Nat.add_assoc]

theorem blocks (hc : Covers s n xs) (j : Int) :
    n < (30*xs.length+27)*(tally (Ring j 3) s n+1) := by
  let k := 30*xs.length+27
  have hk : 0<k := by unfold k;omega
  change n < k*_
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : k≤n
    · have hp := outer_visit hc j hn
      change 0<tally (Ring j 3) s k at hp
      have hs : Covers (run s k) (n-k) xs := by
        intro i hi
        unfold trace
        rw [←run_add]
        exact hc _ (by omega)
      have ht := ih (n-k) (by omega) hs
      have hh := append (Ring j 3) s k (n-k)
      rw [show k+(n-k)=n by omega] at hh
      have hm := Nat.mul_le_mul_left k
        (show tally (Ring j 3) (run s k) (n-k)+1+1 ≤ tally (Ring j 3) s n+1 by omega)
      rw [Nat.mul_succ] at hm
      omega
    · exact Nat.lt_of_lt_of_le (by omega : n<k) (Nat.le_mul_of_pos_right _ (by omega))

def charge (T K : Nat) := (30*T+27)*(4*T+1)^3*(K+(4*T+1))

/-- T can come from any cover of the queried support, with no board
restriction. K is the number of visits to columns j modulo 11. -/
theorem time_cover (hc : Covers s n xs) (j : Int) :
    n < charge xs.length (mass Prod.fst j s n) := by
  have h := band hc j 3
  have ht := blocks hc j
  unfold charge
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (by omega))

end
end LangtonsAnt.Picket.Time
