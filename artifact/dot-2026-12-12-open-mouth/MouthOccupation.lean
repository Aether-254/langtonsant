import MouthWiden

/-!
# Occupation above a cut relative to time outside a chosen pocket

Every visit uses a vertical edge, except possibly for the virtual
arrival at the very beginning. Both adjacent cut counts therefore
bound occupation of each row, even with arbitrary, long interruptions.
-/

namespace LangtonsAnt.Mouth
open StripFour (cross heading_step)

noncomputable section
open scoped Classical

variable {X Y Z : Int} {s : State} {n W H K : Nat}

theorem spill_mono (X : Int) (W H : Nat) (s : State) (n : Nat) (h : Y≤Z) :
    spill X Z W H s n ≤ spill X Y W H s n := by
  apply tally_mono
  intro p
  unfold miss
  omega

def initial (Y : Int) (s : State) : Nat :=
  if s.pos.2=Y ∧ s.dir.horizontal=false then 1 else 0

def delta (Y : Int) (s : State) : Nat :=
  if cross Y s.pos.2 (step s).pos.2 then 1 else 0

theorem crossings_step (Y : Int) (s : State) (n : Nat) :
    crossings Y s (n+1) = crossings Y (step s) n + delta Y s := by
  unfold crossings delta
  rw [StripFour.word]
  split <;> simp

private theorem local_step (Y : Int) (s : State) :
    (if s.pos.2=Y then 1 else 0) + initial Y (step s) ≤
      delta Y s + delta (Y+1) s + initial Y s := by
  unfold initial
  rw [heading_step]
  cases hd : s.dir.horizontal with
  | false =>
    simp only [Bool.not_false,Bool.true_eq_false,and_false,↓reduceIte,and_true]
    omega
  | true =>
    have hv : (step s).pos.2=s.pos.2+1 ∨ (step s).pos.2=s.pos.2-1 := by
      cases hh : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hh,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    simp only [Bool.not_true,Bool.true_eq_false,and_false,↓reduceIte,and_true]
    unfold delta
    split <;> split <;> split <;> split <;> simp only [cross] at * <;> omega

theorem row_visits (Y : Int) (s : State) (n : Nat) :
    tally (fun p => p.2=Y) s n ≤ crossings Y s n + crossings (Y+1) s n + initial Y s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hh := ih (step s)
    have he := local_step Y s
    rw [tally_step,crossings_step,crossings_step]
    by_cases h : s.pos.2=Y <;> simp only [h,↓reduceIte] at he ⊢
      <;> omega

theorem row_bound (hK : spill X Y W H s n ≤ K) (hZ : Y≤Z) :
    tally (fun p => p.2=Z) s n ≤ 2*((22*K+47)*(4*H+1)^degree W)+1 := by
  have hl := through (Nat.le_trans (spill_mono X W H s n hZ) hK)
  have hu := through (Nat.le_trans (spill_mono X W H s n (Z:=Z+1) (by omega)) hK)
  have hr := row_visits Z s n
  have hn : initial Z s≤1 := by unfold initial; split <;> omega
  omega

theorem band_bound (hK : spill X Y W H s n ≤ K) (r : Nat) :
    tally (fun p => Y≤p.2 ∧ p.2<Y+r) s n ≤ r*(2*((22*K+47)*(4*H+1)^degree W)+1) := by
  induction r with
  | zero =>
    rw [tally_empty (by intro p; omega)]
    omega
  | succ r ih =>
    have ht := tally_le (f:=fun p => Y≤p.2 ∧ p.2<Y+(↑(r+1):Int))
      (g:=fun p => Y≤p.2 ∧ p.2<Y+r) (h:=fun p => p.2=Y+r)
      (by intro p; omega) s n
    have hc := row_bound (Z:=Y+r) hK (by omega)
    rw [Nat.succ_mul r]
    omega

def upper (Y : Int) := tally (fun p => Y≤p.2)

theorem occupation (hK : spill X Y W H s n ≤ K) :
    upper Y s n ≤ K + H * (2*((22*K+47)*(4*H+1)^degree W)+1) := by
  have he := tally_le (f:=fun p => Y≤p.2) (g:=miss X Y W H)
    (h:=fun p => Y≤p.2 ∧ p.2<Y+H) (by intro p; unfold miss; omega) s n
  have hb := band_bound hK H
  unfold upper
  unfold spill at hK
  omega

/-- For arbitrary trajectories: if K bounds queries above the cut and
outside the chosen pocket, it also controls *all* queries above the cut. -/
theorem relative (hK : spill X Y W H s n ≤ K) :
    upper Y s n ≤ (11*K+24)*(4*H+1)^(degree W+1) := by
  let a := (4*H+1)^degree W
  have hp : 1≤a := Nat.pow_pos (by omega)
  have hk : K≤K*a := Nat.le_mul_of_pos_right K hp
  have hh : H≤H*a := Nat.le_mul_of_pos_right H hp
  have hu := occupation hK
  change upper Y s n ≤ K + H*(2*((22*K+47)*a)+1) at hu
  rw [Nat.pow_succ]
  change upper Y s n ≤ (11*K+24)*(a*(4*H+1))
  rw [←Nat.mul_assoc,Nat.mul_comm ((11*K+24)*a),Nat.add_mul (4*H) 1,Nat.one_mul]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm H 2,
    Nat.mul_left_comm H 11,Nat.mul_left_comm H 22,Nat.mul_left_comm H 24,
    Nat.mul_left_comm H 47] at hu ⊢
  omega

theorem forced_spill (h : (11*K+24)*(4*H+1)^(degree W+1) < upper Y s n) (X : Int) :
    K < spill X Y W H s n := by
  by_cases he : spill X Y W H s n≤K
  · exact False.elim ((Nat.not_lt_of_ge (relative he)) h)
  omega

end
end LangtonsAnt.Mouth
