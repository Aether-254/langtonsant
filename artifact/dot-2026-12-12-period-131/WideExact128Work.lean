import ChartWork
import WideExact128

namespace LangtonsAnt.RankPorts.ChartWork
open Packed

def exact128 (t : Atlas) : Spec :=
  ⟨WideExact128.options t,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (WideExact128.bottom.advance c z),
    fun _ => true⟩

theorem exact128_eq (t : Atlas) (n : Nat) (c : Cursor) :
    (exact128 t).verify n c = WideExact128.verify t n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Spec.verify, WideExact128.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [Spec.check,exact128,WideExact128.check,he]
    | some m =>
      simp only [Spec.check,exact128,WideExact128.check,he,Option.map_some]
      change (exact128 t).verify n (WideExact128.bottom.advance c z m) =
        WideExact128.verify t n (WideExact128.bottom.advance c z m)
      exact ih _

#print axioms exact128_eq
end LangtonsAnt.RankPorts.ChartWork
