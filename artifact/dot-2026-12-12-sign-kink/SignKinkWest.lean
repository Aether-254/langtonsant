import SignKinkSnapshot

/-!
# A lexicographic separation covering every translated copy

The first 104 post-entrance queries have x<−14, or x=−14 and
y≤8. Translation by (−2,−2) then puts every later block strictly
to their left. No bounding rectangle for the later ant is used.
-/

namespace LangtonsAnt.SignTrace.Kink
open Oblique.Clock (mark9976 landed9976 first_clock flat flat_eq)

def West (q : Point) := q.1 < -14 ∨ q.1 = -14 ∧ q.2≤8

instance (q : Point) : Decidable (West q) := by unfold West;infer_instance

def within : Nat → PackedState → Bool
  | 0,_ => true
  | n+1,s => decide (InBox s.pos ∧ West s.pos) && within n (flat s)

theorem within_sound {s : PackedState} {n : Nat} (h : within n s=true) :
    ∀ i, i<n → West (run s.toState i).pos := by
  induction n generalizing s with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [within,Bool.and_eq_true,decide_eq_true_eq,flat_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1.2
    | succ i =>
      have hh := ih h.2 i (by omega)
      rw [PackedState.toState_step _ h.1.1] at hh
      change West (run (run s.toState 1) i).pos at hh
      rw [←run_add,show 1+i=i.succ by omega] at hh
      exact hh

set_option maxRecDepth 10000 in
theorem within_check : InBox mark9976.pos ∧ within 104 (flat mark9976)=true := by
  decide +kernel

theorem initial_block (i : Nat) (hi : i<104) : West (run blank (9977+i)).pos := by
  have hh := within_sound within_check.2 i hi
  rw [flat_eq,PackedState.toState_step _ within_check.1,landed9976,←run_succ,
    ←run_add] at hh
  exact hh

theorem forever (n : Nat) (hn : 9977≤n) : West (run blank n).pos := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n<10081
    · have hh := initial_block (n-9977) (by omega)
      rwa [show 9977+(n-9977)=n by omega] at hh
    have hh := ih (n-104) (by omega) (by omega)
    have ht := (first_clock.shift (n-104) (by omega)).1
    rw [show n-104+104=n by omega] at ht
    rw [ht]
    left
    unfold West at hh
    dsimp only
    omega

end LangtonsAnt.SignTrace.Kink
