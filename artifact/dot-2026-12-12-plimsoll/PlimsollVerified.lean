import PlimsollCompass
import ForelandVerified

/-!
# Finite-window displacement from distinct active ink

The initial state is arbitrary. For a subwindow the active
set is computed on its own initial board, not on the original
board of some longer orbit.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

theorem dominant (p q : Point) :
    ∃ r, axis r q-axis r p=(box q p:Int) := by
  by_cases a : (q.1-p.1).natAbs≤(q.2-p.2).natAbs
  · by_cases b : p.2≤q.2
    · exact ⟨.east,by simp only [axis,rotatePoint,box];omega⟩
    exact ⟨.west,by simp only [axis,rotatePoint,box];omega⟩
  by_cases b : p.1≤q.1
  · exact ⟨.north,by simp only [axis,rotatePoint,box];omega⟩
  exact ⟨.south,by simp only [axis,rotatePoint,box];omega⟩

theorem directional (r : Direction) (s : State) (N : Nat) :
    42*(axis r (run s N).pos-axis r s.pos)≤(N:Int)+321*((columns r s N).length+1:Int) :=
  signed Verified.eastern r s N

theorem physical (s : State) (N : Nat) :
    42*box (run s N).pos s.pos≤N+321*((active s N).length+1) := by
  obtain ⟨r,h⟩ := dominant s.pos (run s N).pos
  have v := directional r s N
  rw [h] at v
  have w := projection r s N
  omega

theorem window (s : State) (i N : Nat) :
    42*box (run s (i+N)).pos (run s i).pos≤N+321*((active (run s i) N).length+1) := by
  rw [run_add]
  exact physical _ _

theorem listed (s : State) (N : Nat) (ps : List Point)
    (a : ∀ i<N, s.board (run s i).pos=true → (run s i).pos∈ps) :
    42*box (run s N).pos s.pos≤N+321*(ps.length+1) := by
  have b : active s N ⊆ ps := by
    intro p h
    obtain ⟨⟨i,v,rfl⟩,k⟩ := active_iff.mp h
    exact a _ v k
  have d := (simple s N).1.length_le_of_subset b
  exact Nat.le_trans (physical s N)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (Nat.add_le_add d (Nat.le_refl _))))

#print axioms dominant
#print axioms directional
#print axioms physical
#print axioms window
#print axioms listed
end LangtonsAnt.Foreland.Plimsoll
