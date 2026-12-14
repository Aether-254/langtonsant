import PressurePairs
import SparkBalance

/-!
# All-period cardinalities at an arbitrary row

We pass from per-lane ports to the actual layer traffic. All four
cardinalities transport across each grid cut, with the lane permutation
depending on absolute checkerboard parity. No timestamp is compared.
-/
namespace LangtonsAnt.RankPorts.Pressure
open TwoCellDiagonal Peek TwinWall OddTransit Spark
variable (w : Word)

def count (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  traffic P r t (beta r) s

def face (s : Bool) (t : Int) := shape (w.pins s t)

theorem lane_count (s a l : Bool) (t : Int) :
    (w.pins s t a l).length =
      (layerPhases w.P w.read t).countP (fun i =>
        (if a then alpha w.read i else beta w.read i) == s && lane (wordPos w.read i) == l) := by
  simp only [Word.pins, ports, port, Word.row, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter]
  rw [(w.ranked_perm t l).countP_congr
    (p' := fun i => (if a then alpha w.read i else beta w.read i) == s)
    (by intro i _; cases a <;> rfl)]
  rw [classPhases2, Drift.classPhases, List.countP_filter,layerPhases,List.countP_filter]
  apply List.countP_congr
  intro i hi
  simp only [sameClass_two_negTwo_classRep]
  cases s <;> cases a <;> cases l <;> cases lane (wordPos w.read i) <;> simp

theorem pins_flow (s a : Bool) (t : Int) :
    flow (w.pins s t) a = count w.P w.read t s := by
  rw [flow,lane_count,lane_count,count]
  have hz : layer (wordDrift w.P w.read) = 0 := by rw [w.drift];rfl
  cases a
  · rw [traffic,← List.countP_eq_length_filter]
    symm
    apply split_count
    intro i _
    cases beta w.read i <;> cases lane (wordPos w.read i) <;> cases s <;> rfl
  · rw [← balance w.ok hz,traffic,← List.countP_eq_length_filter]
    symm
    apply split_count
    intro i _
    cases alpha w.read i <;> cases lane (wordPos w.read i) <;> cases s <;> rfl

theorem face_total (s : Bool) (t : Int) : Peek.total (face w s t) = count w.P w.read t s :=
  pins_flow w s true t

theorem face_valid (s : Bool) (t : Int) : valid (face w s t) := by
  change flow (w.pins s t) true = flow (w.pins s t) false
  rw [pins_flow,pins_flow]

theorem match_faces (s : Bool) (t : Int) :
    compatible (parity t) (face w s t) (face w (!s) t) = true := by
  have h := w.compatible_row s t
  rw [w.opposite] at h
  exact h

theorem transfer_face (s : Bool) (t : Int) :
    face w (!s) (t+sign s) = shift (parity t) (face w s t) := by
  rw [show t+sign s=t-sign (!s) by cases s <;> simp [sign] <;> omega]
  simp only [face,shape,w.counts,w.opposite,Bool.not_not]
  cases parity t <;> rfl

theorem transfer_count (s : Bool) (t : Int) :
    count w.P w.read (t+sign s) (!s) = count w.P w.read t s := by
  rw [←face_total,←face_total,transfer_face]
  have h := face_valid w s t
  unfold valid at h
  cases parity t <;> simp [shift,Peek.total,h,Nat.add_comm]

end LangtonsAnt.RankPorts.Pressure
