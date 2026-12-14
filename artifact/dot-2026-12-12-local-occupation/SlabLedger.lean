import SlabBase

/-!
# Exact incidence identity on a slab

For y from Y to Y+m, vertical edges wholly inside are counted twice,
and crossings of either outside cut are counted once. Only a virtual
initial arrival and a terminal arrival can change the visit count.
-/

namespace LangtonsAnt.Mouth.Local
open StripFour (traffic cross heading_step)
noncomputable section
open scoped Classical

variable {X Y : Int} {s : State} {n m H : Nat}

def inflow (Y : Int) (H : Nat) (s : State) : Nat :=
  if zone Y H s.pos ∧ s.dir.horizontal=false then 1 else 0

theorem slab_succ (Y : Int) (m : Nat) (s : State) (n : Nat) :
    slab Y (m+1) s n = slab Y m s n + tally (fun p => p.2=Y+m) s n := by
  unfold slab
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tally_step,tally_step,tally_step,ih]
    split <;> split <;> split <;> simp only [zone] at * <;> omega

private theorem local_incidence (Y : Int) (s : State) :
    (if s.pos.2=Y then 1 else 0) + initial Y (step s) =
      delta Y s + delta (Y+1) s + initial Y s := by
  unfold initial
  rw [heading_step]
  cases hd : s.dir.horizontal with
  | false =>
    have he := StripFour.moves_horizontally hd
    simp [delta,he,cross]
  | true =>
    have hv : (step s).pos.2=s.pos.2+1 ∨ (step s).pos.2=s.pos.2-1 := by
      cases hh : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hh,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    simp only [Bool.not_true,Bool.true_eq_false,and_false,↓reduceIte,and_true]
    unfold delta
    split <;> split <;> split <;> split <;> simp only [cross] at * <;> omega

theorem row_balance (Y : Int) (s : State) (n : Nat) :
    tally (fun p => p.2=Y) s n + initial Y (run s n) =
      crossings Y s n + crossings (Y+1) s n + initial Y s := by
  induction n generalizing s with
  | zero => simp [crossings,StripFour.word,tally,times]
  | succ n ih =>
    have := ih (step s)
    have := local_incidence Y s
    rw [tally_step,crossings_step,crossings_step,
      show run s (n+1) = run (step s) n by rw [Nat.add_comm n 1,run_add]; rfl]
    by_cases he : s.pos.2=Y <;> simp only [he,↓reduceIte] at * <;> omega

theorem inflow_succ (Y : Int) (m : Nat) (s : State) :
    inflow Y (m+1) s = inflow Y m s + initial (Y+m) s := by
  unfold inflow initial
  cases s.dir.horizontal with
  | true => simp
  | false =>
    split <;> split <;> split <;> simp only [zone,and_true] at * <;> omega

theorem balance (Y : Int) (m : Nat) (s : State) (n : Nat) :
    slab Y (m+1) s n + inflow Y (m+1) (run s n) =
      2 * traffic 0 Y s n m + crossings Y s n +
        crossings (Y+m+1) s n + inflow Y (m+1) s := by
  induction m with
  | zero =>
    have he (t : State) : inflow Y 1 t=initial Y t := by
      rw [inflow_succ Y 0]
      have hz : inflow Y 0 t=0 := by unfold inflow zone; split <;> omega
      simp [hz]
    have hs : slab Y 1 s n = tally (fun p => p.2=Y) s n := by
      rw [slab_succ Y 0]
      have hz : slab Y 0 s n=0 := tally_empty (by intro p; unfold zone; omega) s n
      simp [hz]
    simpa only [hs,he,traffic,Int.natCast_zero,Int.add_zero,Nat.mul_zero,Nat.zero_add]
      using row_balance Y s n
  | succ m ih =>
    rw [slab_succ Y (m+1),inflow_succ Y (m+1),inflow_succ Y (m+1),traffic]
    have hr := row_balance (Y+↑(m+1)) s n
    rw [show Y+↑(m+1)=Y+m+1 by omega] at hr ⊢
    unfold crossings at *
    omega

/-- The leak count only concerns the first m rows. The time count
only concerns the first m+1 rows. -/
theorem average (X Y : Int) (m : Nat) (s : State) (n : Nat) :
    (2*m+5) * crossings Y s n + 5 * crossings (Y+m+1) s n ≤
      12*(m*m)+16*m+44*(m * leaks X Y 5 m s n)+5*(slab Y (m+1) s n+1) := by
  have := sum_compare (Nat.le_of_eq (five_difference X Y m s n))
  rw [Nat.mul_succ] at this
  have := balance Y m s n
  have : inflow Y (m+1) (run s n) ≤ 1 := by unfold inflow; split <;> omega
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end
end LangtonsAnt.Mouth.Local
