import FoldExact
import BoundedMemory

namespace LangtonsAnt.FreshPieces.Fold

def compass : List Direction := [.north,.east,.south,.west]

theorem mem_compass (r : Direction) : r∈compass := by
  cases r <;> decide

theorem east_frame {v : Point} (hv : v ≠ (0,0)) :
    ∃ r : Direction, r∈compass ∧ 0 < (rotatePoint r v).1 := by
  cases v with
  | mk x y =>
    have hd : x>0 ∨ y>0 ∨ x<0 ∨ y<0 := by
      apply Classical.byContradiction
      intro h
      apply hv
      exact Prod.ext (by dsimp at *;omega) (by dsimp at *;omega)
    rcases hd with h|h|h|h
    · exact ⟨.north,mem_compass _,h⟩
    · exact ⟨.east,mem_compass _,h⟩
    · exact ⟨.south,mem_compass _,(by change 0< -x;omega)⟩
    · exact ⟨.west,mem_compass _,(by change 0< -y;omega)⟩

/-- Finite search over all frames, with the original displacement in
the input. In particular, zero drift and zero period are rejected. -/
def possibleAll (v : Point) (P : Nat) : Bool :=
  compass.any fun r =>
    decide (0<(rotatePoint r v).1) && possible (rotatePoint r v) P

theorem possibleAll_seed {v : Point} {P : Nat} (h : possibleAll v P=true) :
    ∃ (r : Direction) (ys : List Int),
      r∈compass ∧ accepts (rotatePoint r v) P ys=true ∧
      FiniteSupport (rotateState (inverseRotation r) (seed P ys)).board ∧
      HighwayFrom (rotateState (inverseRotation r) (seed P ys)) 0 P v ∧
      0<P := by
  obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp h
  obtain ⟨_,hh⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨ys,ha,ht⟩ := possible_iff.mp hh
  have hf := finiteSupport_rotate (seed_finite P ys) (inverseRotation r)
  have hwy := HighwayFrom.rotate (test_highway ht) (inverseRotation r)
  rw [rotatePoint_inverse] at hwy
  exact ⟨r,ys,hr,(by rw [accepts,ha,ht];rfl),hf,hwy,(test_positive ht).2⟩

theorem possibleAll_iff {v : Point} {P : Nat} :
    possibleAll v P=true ↔
      0<P ∧ ∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P v := by
  constructor
  · intro h
    obtain ⟨r,ys,_,_,hf,hh,hp⟩ := possibleAll_seed h
    exact ⟨hp,_,0,hf,hh⟩
  · rintro ⟨hp,s,T,hf,hh⟩
    obtain ⟨r,hr,he⟩ := east_frame (hh.drift_ne_zero hp)
    exact List.any_eq_true.mpr ⟨r,hr,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true he,(hh.rotate r).fold_possible (finiteSupport_rotate hf r) he⟩⟩

theorem possibleAll_iff_start {v : Point} {P : Nat} :
    possibleAll v P=true ↔
      0<P ∧ ∃ s : State, FiniteSupport s.board ∧ HighwayFrom s 0 P v := by
  constructor
  · intro h
    obtain ⟨r,ys,_,_,hf,hh,hp⟩ := possibleAll_seed h
    exact ⟨hp,_,hf,hh⟩
  · rintro ⟨hp,s,hf,hh⟩
    exact possibleAll_iff.mpr ⟨hp,s,0,hf,hh⟩

#print axioms east_frame
#print axioms possibleAll_seed
#print axioms possibleAll_iff
#print axioms possibleAll_iff_start
end LangtonsAnt.FreshPieces.Fold
