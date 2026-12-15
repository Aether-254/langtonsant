import Paired136Fast
import ChartWork

namespace LangtonsAnt.RankPorts
open Packed Wide136Sight

theorem paired136_checked_span {t : Atlas}
    (hroot : ∀ side, marked t side 0 0 0 (shape empty)=true)
    (hchart : ∀ side, Paired136Chart.verify t side 11 start=true)
    (hfull : ∀ side, Paired136Fast.verify t side 13 start=true)
    (w : WideWord) (hH : w.horizon=horizon) : w.span≤13 := by
  by_cases hw : 14≤w.span
  · obtain ⟨s,hm⟩ := short_side w hH hw
    obtain ⟨k,hk,hs⟩ := WideBand.seam w s
    obtain ⟨f,hord⟩ := (WideBand.recut w k hk).view_order s
    have hcov := Paired136Chart.verified (hroot (!s)) (hchart (!s))
    exact False.elim (Paired136Fast.dead hcov (hfull s)
      (WideBand.recut w k hk) hH hw f hs hord hm)
  · omega

theorem paired136_span_of_checks {t : Atlas}
    (hroot : ∀ side, marked t side 0 0 0 (shape empty)=true)
    (hchart : ∀ side, Paired136Chart.verify t side 11 start=true)
    (hfull : ∀ side, Paired136Fast.verify t side 13 start=true)
    {P : Nat} (hP : P≤136) {w : Nat→Bool}
    (hc : ConsistentWord P w) (hd : wordDrift P w=(2,-2)) :
    layerWidth P w≤13 := by
  let u : WideWord := ⟨P,w,hc,hd,horizon,hP,0,hc.period_pos⟩
  have hs := paired136_checked_span hroot hchart hfull u rfl
  change (layerWidth P w).toNat≤13 at hs
  omega

namespace Paired136Spec

def chart (t : Atlas) (s : Bool) : ChartWork.Spec :=
  ⟨Paired136Chart.options,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((Paired136Chart.query s).advance c z),
    fun b => marked t s b.depth b.even b.oddCost (shape b.front)⟩

def scan (t : Atlas) (s : Bool) : ChartWork.Spec :=
  ⟨Paired136Fast.options t s,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((Paired136Fast.query s).advance c z),
    fun _ => true⟩

theorem chart_eq (t : Atlas) (s : Bool) (n : Nat) (c : Cursor) :
    (chart t s).verify n c=Paired136Chart.verify t s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify,Paired136Chart.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check,chart,Paired136Chart.check,he]
    | some m =>
      simp only [ChartWork.Spec.check,chart,Paired136Chart.check,he,Option.map_some]
      let k := (Paired136Chart.query s).advance c z m
      change (marked t s k.depth k.even k.oddCost (shape k.front) &&
        (chart t s).verify n k) = (marked t s k.depth k.even k.oddCost (shape k.front) &&
        Paired136Chart.verify t s n k)
      rw [ih]

theorem scan_eq (t : Atlas) (s : Bool) (n : Nat) (c : Cursor) :
    (scan t s).verify n c=Paired136Fast.verify t s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify,Paired136Fast.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check,scan,Paired136Fast.check,he]
    | some m =>
      simp only [ChartWork.Spec.check,scan,Paired136Fast.check,he,Option.map_some]
      change (scan t s).verify n ((Paired136Fast.query s).advance c z m) =
        Paired136Fast.verify t s n ((Paired136Fast.query s).advance c z m)
      exact ih _

#print axioms chart_eq
#print axioms scan_eq
end Paired136Spec

#print axioms paired136_span_of_checks
end LangtonsAnt.RankPorts
