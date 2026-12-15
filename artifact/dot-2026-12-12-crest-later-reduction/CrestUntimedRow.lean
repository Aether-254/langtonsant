import CrestShapeTerminal
import VaultShape
import PelagicCell

namespace LangtonsAnt.RankPorts.Vault.Word
open Triad (Rail)
open TwoCellDiagonal
open OddTransit

/-! Clock normalization is immaterial for the port counts at one row.
This permits a terminal shape test beyond the trimmed clock window. -/
private theorem lane_at {w : Word} {r : Rail} {i : Nat} :
    ((wordPos w.read i).1%3=(w.anchor.val+r.val)%3) ↔ Triad.rail w.anchor (wordPos w.read i)=r := by
  rw [Triad.rail_eq]
  have h := r.val_bounds
  omega

theorem port_slot (w : Word) (s near a : Bool) (t : Int) (r : Rail) :
    (Triad.ports near (w.row s t) a r).length =
      Pelagic.slot w.P w.read t (if near then s else !s) a ((w.anchor.val+r.val)%3) := by
  let u := if near then s else !s
  have hcell : Pelagic.cell w.P w.read t ((w.anchor.val+r.val)%3) =
      Drift.classPhases Triad.vector w.P w.read (Triad.cell w.anchor t r) := by
    simp only [Pelagic.cell,layerPhases,List.filter_filter,Drift.classPhases]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_true_eq,Triad.same_cell]
    have he : OddTransit.Light.lane w.P w.read i=(wordPos w.read i).1%3 := by
      unfold OddTransit.Light.lane
      rw [w.drift]
      rfl
    rw [he,lane_at]
    exact and_comm
  rw [Pelagic.slot_cell,hcell]
  simp only [Triad.ports,port,row,List.length_map,List.filter_map,←List.countP_eq_length_filter,ids]
  rw [(Delay.ranked_perm w.drift Triad.nz (Triad.cell w.anchor t r)).countP_congr
    (p' := fun i => (if a then alpha w.read i else beta w.read i) == u)]
  intro i _
  change (((if a then (w.event s i).enters else (w.event s i).exits) == near)) =
    ((if a then alpha w.read i else beta w.read i) == u)
  unfold event u
  cases near <;> cases a <;> cases s <;> cases alpha w.read i <;> cases beta w.read i <;> rfl

theorem compatible_untimed (w : Word) (s : Bool) (d : Nat) :
    Triad.compatible (odd d) (Triad.shape (w.front s d)) (w.beyond s d)=true := by
  let t := w.layerAt s d
  have hh (r : Rail) : laneOK (odd d)
      (Triad.ports true (w.row s t) true r).length
      (Triad.ports true (w.row s t) false r).length
      (Triad.ports false (w.row s t) true r).length
      (Triad.ports false (w.row s t) false r).length=true := by
    simp only [w.port_slot,↓reduceIte]
    rw [←w.layerAt_parity s d]
    exact Pelagic.compatible w.ok w.zero (by rw [w.drift];exact Triad.nz) t s _
  simp only [Triad.compatible,Triad.shape,front,strip,beyond,Bool.and_eq_true]
  exact ⟨⟨hh .red,hh .blue⟩,hh .gold⟩

theorem terminal_has_shape (w : Word) (s : Bool) (d cap : Nat)
    (h : d<w.span) (hc : w.cross s d≤cap) (f : Nat → Triad.Shape → Bool)
    (hf : f (w.cross s d) (Triad.shape (w.front s (d+1)))=true) :
    Triad.Terminal.feasible (odd d) s (Triad.shape (w.front s d)) cap f=true := by
  apply Triad.Terminal.may_continue (b:=w.beyond s d)
    (w.compatible_untimed s d) (w.beyond_valid s d)
  · rw [w.beyond_total]
    exact w.cross_pos s h
  · rwa [w.beyond_total]
  · rwa [w.beyond_total,←w.beyond_shape]

#print axioms port_slot
#print axioms compatible_untimed
#print axioms terminal_has_shape
end LangtonsAnt.RankPorts.Vault.Word
