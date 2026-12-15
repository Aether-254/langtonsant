import ChartWork
import WideExact132W14

namespace LangtonsAnt.RankPorts.ChartWork
open Packed

def exact132W14 (t : Atlas) : Spec :=
  ⟨WideExact132W14.options t,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (WideExact132W14.bottom.advance c z),
    fun _ => true⟩

theorem exact132W14_eq (t : Atlas) (n : Nat) (c : Cursor) :
    (exact132W14 t).verify n c = WideExact132W14.verify t n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Spec.verify, WideExact132W14.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [Spec.check,exact132W14,WideExact132W14.check,he]
    | some m =>
      simp only [Spec.check,exact132W14,WideExact132W14.check,he,Option.map_some]
      change (exact132W14 t).verify n (WideExact132W14.bottom.advance c z m) =
        WideExact132W14.verify t n (WideExact132W14.bottom.advance c z m)
      exact ih _

#print axioms exact132W14_eq
end LangtonsAnt.RankPorts.ChartWork
