import RootEight

/-!
# Local-time lines at slopes 4 and 8

Four consecutive query sites are distinct. The earlier 42/5 bound then
implies the sharp slope-8 line, except for a hypothetical five hits in
20 queries. Such a block would have to hit at both endpoints, which are
an odd number of steps apart.
-/

namespace LangtonsAnt.RangePower.Root.Lines

private theorem axis_step (s : State) :
    (step s).dir.horizontal = !s.dir.horizontal := by
  change (turn (s.board s.pos) s.dir).horizontal = !s.dir.horizontal
  cases s.dir <;> cases s.board s.pos <;> rfl

theorem odd_return (s : State) (j : Nat) : (run s (2*j+1)).pos ≠ s.pos := by
  intro he
  have hp := same_cell_same_axis s (m:=2*j+1) (n:=0) he
  have hu (k : Nat) : (run s (2*k+1)).dir.horizontal = !s.dir.horizontal := by
    induction k with
    | zero => exact axis_step s
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,run_succ,run_succ,axis_step,axis_step,ih]
      simp
  rw [hu,run_zero] at hp
  cases h : s.dir.horizontal <;> simp [h] at hp

theorem two_return (s : State) : (run s 2).pos ≠ s.pos := by
  have hu (p : Point) (d : Direction) (b : Bool) : move (move p d) (turn b d) ≠ p := by
    cases d <;> cases b <;> simp [turn,Direction.left,Direction.right,move,Prod.ext_iff] <;> omega
  exact hu s.pos (step s).dir ((step s).board (step s).pos)

theorem first_four (s : State) {k : Nat} (hk : 0 < k) (he : k ≤ 4) :
    visits s k s.pos=1 := by
  have hu : (run s 1).pos ≠ s.pos := odd_return s 0
  have hv : (run s 2).pos ≠ s.pos := two_return s
  have hw : (run s 3).pos ≠ s.pos := odd_return s 1
  have hs : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hs with rfl|rfl|rfl|rfl <;>
    simp only [visits,DiagonalStrip.visitTimes,List.range_succ,List.range_zero,
      List.filter_append,List.filter_cons,List.filter_nil,run_zero,hu,hv,hw] <;> simp

theorem four_ceiling (s : State) (p : Point) (n : Nat) : 4*visits s n p ≤ n+3 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n=0
    · simp [hn,visits,DiagonalStrip.visitTimes]
    by_cases he : s.pos=p
    · subst p
      by_cases ht : n ≤ 4
      · rw [first_four _ (by omega) ht];omega
      have hu := split s s.pos 4 (n-4)
      rw [Nat.add_sub_of_le (by omega : 4 ≤ n),first_four (k:=4) _ (by decide) (by decide)] at hu
      have hw := ih (n-4) (by omega) (run s 4)
      omega
    · have hz : visits s 1 p=0 := by simp [visits,DiagonalStrip.visitTimes,List.range_succ,he]
      have hu := split s p 1 (n-1)
      rw [Nat.add_sub_of_le (by omega : 1 ≤ n),hz] at hu
      have hw := ih (n-1) (by omega) (run s 1)
      omega

theorem twenty (s : State) (p : Point) : visits s 20 p ≤ 4 := by
  by_cases he : s.pos=p
  · have hn : (run s 19).pos ≠ p := by rw [←he];exact odd_return s 9
    have hz : visits (run s 19) 1 p=0 := by simp [visits,DiagonalStrip.visitTimes,List.range_succ,hn,-run_succ]
    have hu := split s p 19 1
    rw [show 19+1=20 by rfl,hz] at hu
    have hw := eight_ceiling s p 19
    omega
  · have hz : visits s 1 p=0 := by simp [visits,DiagonalStrip.visitTimes,List.range_succ,he]
    have hu := split s p 1 19
    rw [show 1+19=20 by rfl,hz] at hu
    have hw := eight_ceiling (run s 1) p 19
    omega

theorem line_eight (s : State) (p : Point) (n : Nat) : 8*visits s n p ≤ n+19 := by
  have hh := four_ceiling s p n
  have he := eight_ceiling s p n
  by_cases ht : n=20
  · subst n
    have hu := twenty s p
    omega
  · omega

end LangtonsAnt.RangePower.Root.Lines
