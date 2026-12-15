import Paired136CutBudget
import Paired136Data

namespace LangtonsAnt.RankPorts.Paired136CutBudget
open Packed Wide136Sight

def plan (t : Atlas) (m : Nat) (s : Bool) : ChartWork.Spec :=
  ⟨options t m s, fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((query s).advance c z),
    fun _ => true⟩

theorem plan_eq (t : Atlas) (m : Nat) (s : Bool) (n : Nat) (c : Cursor) :
    (plan t m s).verify n c = verify t m s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify, verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check, plan, check, he]
    | some a =>
      simp only [ChartWork.Spec.check, plan, check, he, Option.map_some, Bool.true_and]
      let k := (query s).advance c z a
      change (plan t m s).verify n k = verify t m s n k
      exact ih _
#print axioms plan_eq
end LangtonsAnt.RankPorts.Paired136CutBudget
