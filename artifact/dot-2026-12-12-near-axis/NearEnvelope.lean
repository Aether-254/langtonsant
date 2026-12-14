import NearArithmetic

namespace LangtonsAnt.NearAxis

/-- Read the lower bound with nonnegative major and minor coefficients.
No sign choices remain in this expression. -/
def envelope (A B : Int) : Int :=
  max (11*A-19*B) (max (10*A-10*B) (9*A-6*B)) - gap A B

private theorem envelope_bound (a b : Int) :
    envelope a.natAbs b.natAbs = bound a.natAbs b := by
  simp only [envelope,bound,cost]
  omega

theorem envelope_le (a b : Int) :
    envelope (max a.natAbs b.natAbs) (min a.natAbs b.natAbs) ≤ spread a b := by
  by_cases h : (a.natAbs:Int)≤b.natAbs
  · rw [Int.max_eq_right h,Int.min_eq_left h,envelope_bound]
    unfold spread
    omega
  · have h' : (b.natAbs:Int)≤a.natAbs := by omega
    rw [Int.max_eq_left h',Int.min_eq_right h',envelope_bound]
    unfold spread
    omega

theorem separated_envelope {s : State} (hf : FiniteSupport s.board) (a b : Int) (T : Nat) :
    ∃ i j, T≤i ∧ T≤j ∧ level a b (run s i).pos +
      envelope (max a.natAbs b.natAbs) (min a.natAbs b.natAbs) ≤ level a b (run s j).pos := by
  obtain ⟨i,j,hi,hj,h⟩ := separation hf a b T
  have := envelope_le a b
  exact ⟨i,j,hi,hj,by omega⟩

end LangtonsAnt.NearAxis
