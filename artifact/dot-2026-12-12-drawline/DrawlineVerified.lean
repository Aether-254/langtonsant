import DrawlineFirst
import ForelandVerified

/-!
# Causal cones from previously visited cells and first black discoveries

No finite-support assumption. The head at time N is a position
observation, not an extra query charged to this interval.
-/
namespace LangtonsAnt.Foreland.Drawline
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem active (s : State) (N : Nat) :
    42*box s.pos (run s N).pos≤N+22*cost 42 ∨
    ∃ k<N, 0<k ∧ First s k ∧ s.board (run s k).pos=true ∧
      42*box (run s k).pos (run s N).pos≤N-k+22*cost 42 :=
  causal Verified.eastern s N

theorem history (s : State) (l : i≤N) :
    (∃ j≤i, First s j ∧ 42*box (run s j).pos (run s N).pos≤N-i+22*cost 42) ∨
    (∃ j<N, i<j ∧ First s j ∧ s.board (run s j).pos=true ∧
      42*box (run s j).pos (run s N).pos≤N-j+22*cost 42) :=
  window Verified.eastern s l

#print axioms active
#print axioms history
end LangtonsAnt.Foreland.Drawline
