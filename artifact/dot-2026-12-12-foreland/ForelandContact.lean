import ForelandCrater

/-!
# Distance to the true old trace or an active initial mark

The earlier path includes time i. The black alternatives refer
to the board at time zero, not to a black read value. Time N
is a position observation, not one of the N queries.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem contact (u : EastClock) (s : State) (l : i≤N) :
    (∃ j≤i, 42*box (run s j).pos (run s N).pos≤N-i+cost 42) ∨
    (∃ j<N, s.board (run s j).pos=true ∧
      42*box (run s j).pos (run s N).pos≤N-i+cost 42) := by
  by_cases a : ∃ j≤i, 42*box (run s j).pos (run s N).pos≤N-i+cost 42
  · exact .inl a
  right
  apply Classical.byContradiction
  intro w
  let D := (N-i+cost 42)/42+1
  have y (t : Nat) (v : t≤i) : D≤box (run s t).pos (run s N).pos := by
    have b : N-i+cost 42<42*box (run s t).pos (run s N).pos :=
      Nat.lt_of_not_ge fun h => a ⟨t,v,h⟩
    unfold D;omega
  have m (t : Nat) (v : t<N) (x : s.board (run s t).pos=true) :
      D≤box (run s t).pos (run s N).pos := by
    have b : N-i+cost 42<42*box (run s t).pos (run s N).pos :=
      Nat.lt_of_not_ge fun h => w ⟨t,v,x,h⟩
    unfold D;omega
  have p := crater u l y m
  unfold D at p;omega

theorem origin (u : EastClock) (s : State) (N : Nat) :
    42*box s.pos (run s N).pos≤N+cost 42 ∨
    ∃ j<N, s.board (run s j).pos=true ∧ 42*box (run s j).pos (run s N).pos≤N+cost 42 := by
  rcases contact u s (Nat.zero_le N) with ⟨j,l,e⟩|w
  · rw [show j=0 by omega,run_zero] at e
    exact .inl e
  exact .inr w

#print axioms contact
#print axioms origin
end LangtonsAnt.Foreland
