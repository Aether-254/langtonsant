import BasinWingCounts

/-!
# Excursion pressure for arbitrary windows on arbitrary boards

Positions include the instant N, but volumes and projected initial
colors charge only sites queried at times strictly before N. For
each pair of poses the selected axis is the one of greater change
(horizontal on ties), and only that axis is used for its penalty.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray Oblique.Clock Ripple.Fibre

variable {s : State} {N i j R a b : Nat}

theorem Charge.diameter (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hi : i≤N) (hj : j≤N) (s : State) :
    a*apart s i j≤volume s N+(7+R*9)*projected s N i j+(2*b-4) := by
  rw [←reach_volume]
  unfold apart peak projected
  dsimp only [subPoint]
  split
  · rename_i hx
    rw [Nat.max_eq_left hx]
    exact h.columns hb price (all_points s N) (dark_columns s N) hi hj
  · rw [Nat.max_eq_right (by omega)]
    exact h.rows hb price (all_points s N) (dark_rows s N) hi hj

theorem Charge.travel (h : Charge R) (s : State) (N : Nat) :
    total (Spray.travel s N) R≤volume s N+(7+R*9)*projected s N 0 N := by
  rw [←reach_volume]
  unfold Spray.travel peak projected
  dsimp only [subPoint,run_zero]
  split
  · rename_i hx
    rw [Nat.max_eq_left hx]
    exact h.net_columns (all_points s N) (dark_columns s N)
  · rw [Nat.max_eq_right (by omega)]
    exact h.net_rows (all_points s N) (dark_rows s N)

theorem diameter (s : State) (hi : i≤N) (hj : j≤N) :
    6*apart s i j≤volume s N+16*projected s N i j+32 :=
  six_charge.diameter (a:=6) (b:=18) (by decide) (fun d => by unfold wing;omega) hi hj s

theorem window (s : State) (u : Nat) (hi : i≤N) (hj : j≤N) :
    6*peak (subPoint (run s (u+j)).pos (run s (u+i)).pos)≤
      volume (run s u) N+16*initiallyBlack (run s u) N+32 := by
  rw [run_add,run_add]
  have hh := diameter (run s u) hi hj
  have hm := projected_le (run s u) N i j
  unfold apart at hh
  omega

theorem displacement (s : State) (N : Nat) :
    6*Spray.travel s N≤volume s N+16*projected s N 0 N+17 := by
  have hh := six_charge.travel s N
  unfold Tier.total at hh
  omega

theorem finite (s : State) (hf : FiniteSupport s.board) :
    ∃ M, ∀ (N i j : Nat), i≤N → j≤N → 6*apart s i j≤volume s N+M := by
  obtain ⟨M,hm⟩ := finite_cost s hf
  refine ⟨16*M+32,?_⟩
  intro N i j hi hj
  have hh := diameter s hi hj
  have := projected_le s N i j
  have := hm N
  omega

end LangtonsAnt.Basin.Wing
