import GulfShape
import PressureFaces

/-! # Three-rail counts at any layer and transfer to the next face -/
namespace LangtonsAnt.RankPorts.Gulf
open TwoCellDiagonal Vault OddTransit Spark
open Triad (Rail rail nz same_cell shiftShape)
open Pressure (count)
variable (w : Word)

def face (s : Bool) (t : Int) := Triad.shape (w.pins s t)

theorem lane_count (s a : Bool) (l : Rail) (t : Int) :
    (w.pins s t a l).length =
      (layerPhases w.P w.read t).countP (fun i =>
        (if a then alpha w.read i else beta w.read i) == s && rail w.anchor (wordPos w.read i) == l) := by
  simp only [Word.pins, Triad.ports, port, Word.row, Word.ids, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter]
  rw [(Delay.ranked_perm w.drift nz (Triad.cell w.anchor t l)).countP_congr
    (p' := fun i => (if a then alpha w.read i else beta w.read i) == s)
    (by intro i _; cases a <;> rfl)]
  rw [Drift.classPhases,List.countP_filter,layerPhases,List.countP_filter]
  apply List.countP_congr
  intro i hi
  simp [same_cell,and_assoc]
  <;> grind

private theorem split_three {l : List α} {p : α → Bool} {r : α → Rail} :
    l.countP p = l.countP (fun i => p i && r i == .red) +
      l.countP (fun i => p i && r i == .blue) + l.countP (fun i => p i && r i == .gold) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.countP_cons]
    cases p i <;> cases r i <;> simp <;> omega

theorem pins_flow (s a : Bool) (t : Int) :
    Triad.flow (w.pins s t) a = count w.P w.read t s := by
  rw [Triad.flow,lane_count,lane_count,lane_count,count]
  cases a
  · rw [traffic,← List.countP_eq_length_filter]
    exact (split_three (r:=fun i => rail w.anchor (wordPos w.read i))).symm
  · rw [← balance w.ok w.zero,traffic,← List.countP_eq_length_filter]
    exact (split_three (r:=fun i => rail w.anchor (wordPos w.read i))).symm

theorem face_total (s : Bool) (t : Int) : Triad.total (face w s t) = count w.P w.read t s :=
  pins_flow w s true t

theorem face_valid (s : Bool) (t : Int) : Triad.valid (face w s t) := by
  change Triad.flow (w.pins s t) true = Triad.flow (w.pins s t) false
  rw [pins_flow,pins_flow]

theorem match_faces (s : Bool) (t : Int) :
    Triad.compatible (parity t) (face w s t) (face w (!s) t) = true := by
  have h := w.compatible_row s t
  rw [w.opposite] at h
  exact h

theorem transfer_face (s : Bool) (t : Int) :
    face w (!s) (t+sign s) = shiftShape (!s) (parity t) (face w s t) := by
  rw [show t+sign s=t-sign (!s) by cases s <;> simp [sign] <;> omega]
  simp only [face,Triad.shape,w.counts,w.opposite,Bool.not_not]
  cases s <;> cases parity t <;> rfl

theorem transfer_count (s : Bool) (t : Int) :
    count w.P w.read (t+sign s) (!s) = count w.P w.read t s := by
  rw [←face_total,←face_total,transfer_face,Triad.shift_total _ _ _ (face_valid w s t)]

end LangtonsAnt.RankPorts.Gulf
