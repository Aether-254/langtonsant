import Paired140CutBudgetWork

namespace LangtonsAnt.RankPorts.Paired140Replay
open Packed

def chart (t : Atlas) (s : Bool) : ChartWork.Spec :=
  ⟨Paired140Chart.options,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((Paired140Chart.query s).advance c z),
    fun b => marked t s b.depth b.even b.oddCost (shape b.front)⟩

theorem chart_eq (t : Atlas) (s : Bool) (n : Nat) (c : Cursor) :
    (chart t s).verify n c=Paired140Chart.verify t s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify,Paired140Chart.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check,chart,Paired140Chart.check,he]
    | some m =>
      simp only [ChartWork.Spec.check,chart,Paired140Chart.check,he,Option.map_some]
      let k := (Paired140Chart.query s).advance c z m
      change (marked t s k.depth k.even k.oddCost (shape k.front) &&
        (chart t s).verify n k) = (marked t s k.depth k.even k.oddCost (shape k.front) &&
        Paired140Chart.verify t s n k)
      rw [ih]

end LangtonsAnt.RankPorts.Paired140Replay
