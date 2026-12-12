import ObliqueRank

/-! Anisotropic two-wall visit budgets. The east neighbour spends
r+1 units of the available northeast height, the north neighbour one.
This part allows any initial board. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip

variable {s : State} {r W : Nat} {f : Point → Nat}

/-- A(d)=3+2A(d−1)+2A(d−r−1), with negative subscripts zero. -/
def quota (r : Nat) : Nat → Nat
  | 0 => 3
  | n+1 => 3 + 2 * quota r n + 2 * (if r ≤ n then quota r (n-r) else 0)

theorem north_rank (h : Rank s r W f) (p : Point) (hp : seen s p)
    (hq : seen s (move p .north)) : f p + 1 ≤ f (move p .north) := by
  have hl := h.raises _ _ hp hq (by simp [NE, move]; omega)
  have he : cost r (move p .north) = cost r p + 1 := by simp [cost, move, Int.add_assoc]
  rw [he] at hl
  omega

theorem east_rank (h : Rank s r W f) (p : Point) (hp : seen s p)
    (hq : seen s (move p .east)) : f p + r + 1 ≤ f (move p .east) := by
  have hl := h.raises _ _ hp hq (by simp [NE, move]; omega)
  have he : cost r (move p .east) = cost r p + r + 1 := by
    simp only [cost, move, Int.mul_add, Int.mul_one]
    omega
  rw [he] at hl
  omega

theorem unseen {p : Point} (h : ¬ seen s p) (n : Nat) : visitTimes s p n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  exact h ⟨t,(mem_visitTimes.mp ht).2⟩

theorem upper_visits (h : Rank s r W f) (d : Nat) (p : Point) (hd : W ≤ f p + d) (n : Nat) :
    (visitTimes s p n).length ≤ quota r d := by
  induction d using Nat.strongRecOn generalizing p n with
  | ind d ih =>
    by_cases hp : seen s p
    · have hc := bad_visits_charge s p n
      have hv := visits_le_twice_color_add_one s p (!upperColor s p) n
      cases d with
      | zero =>
        have hn : ¬ seen s (move p .north) := by
          intro he
          have hx := north_rank h p hp he
          have hb := h.bounded _ he
          omega
        have he : ¬ seen s (move p .east) := by
          intro he
          have hx := east_rank h p hp he
          have hb := h.bounded _ he
          omega
        simp [unseen hn, unseen he] at hc
        rw [quota]
        omega
      | succ d =>
        have hn : (visitTimes s (move p .north) (n+1)).length ≤ quota r d := by
          by_cases hh : seen s (move p .north)
          · have hx := north_rank h p hp hh
            exact ih d (by omega) _ (by omega) _
          · simp [unseen hh]
        have he : (visitTimes s (move p .east) (n+1)).length ≤
            if r ≤ d then quota r (d-r) else 0 := by
          by_cases hh : seen s (move p .east)
          · have hx := east_rank h p hp hh
            have hb := h.bounded _ hh
            rw [ite_eq_left (by omega)]
            exact ih (d-r) (by omega) _ (by omega) _
          · simp [unseen hh]
        rw [quota]
        omega
    · simp [unseen hp]

theorem lower_visits (h : Rank s r W f) (p : Point) (n : Nat) :
    (visitTimes s p n).length ≤ quota r (f p) := by
  rw [← visitTimes_half_turn]
  apply upper_visits h.half_turn
  have he : rotatePoint .south (rotatePoint .south p) = p :=
    Prod.ext (by change - -p.1 = p.1; omega) (by change - -p.2 = p.2; omega)
  rw [he]
  omega

theorem two_wall_visits (h : Rank s r W f) (p : Point) (n : Nat) :
    (visitTimes s p n).length ≤ quota r (min (f p) (W-f p)) := by
  by_cases hl : f p ≤ W-f p
  · rw [Nat.min_eq_left hl]
    exact lower_visits h p n
  · rw [Nat.min_eq_right (by omega)]
    exact upper_visits h _ p (by omega) n

end LangtonsAnt.Oblique
