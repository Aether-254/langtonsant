import BeamReader

/-!
# Two aligned marks certify the moving axis and expose its leading wall
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

variable {s : State} {a b : Int} {U n P : Nat} {w : Point}

private theorem certified_side {x : Nat → Int} {m : Int}
    (hn : U≤n) (hu : n<U+P) (ha : edge x b n<x (n+1)) :
    Ready x b U P m := by
  have hc := under_crown x U (show n+1-U≤P by omega)
  rw [Nat.add_sub_of_le (by omega)] at hc
  have hm := edge_mono x b hn
  intro _
  omega

theorem repeated_column (h : HighwayFrom s U P w) (hn : U≤n) (hu : n<U+P)
    (ha : newColumn s a b n=true) (hb : newColumn s a b (n+P)=true) :
    w.1≠0 ∧ Reached s a b U P w.1 := by
  have hx := (shifts h).1 n hn
  have hy := (shifts h).1 (n+1) (by omega)
  rw [Nat.add_right_comm] at hy
  have he := head s a b n
  have hw := head s a b (n+P)
  have he' := Int.le_trans (edge_ge (fun j => (run s j).pos.1) b (n+1))
    (edge_mono _ _ (show n+1≤n+P by omega))
  have hw' := Int.le_trans (edge_ge (fun j => -(run s j).pos.1) (-a) (n+1))
    (edge_mono _ _ (show n+1≤n+P by omega))
  unfold newColumn at ha hb
  rw [decide_eq_true_eq] at ha hb
  unfold eastEnd westEnd at he hw ha hb
  refine ⟨by omega,?_⟩
  by_cases hm : 0<w.1
  · exact ⟨certified_side hn hu (by omega),fun h' => by omega⟩
  exact ⟨fun h' => by omega,certified_side hn hu (by omega)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.repeated_column
