import GateFlow

/-!
# Exact equality with the original geometric profile on all inputs
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

open Span Gauge

variable {w xs : List Bool} {n : Nat}

theorem load_ok (h : Piece w xs n) :
    load xs (strip (follow w n))=strip (follow w (n+xs.length)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := h.split
    rw [load,hb,advance,ih hs,List.length_cons,show n+1+bs.length=n+(bs.length+1) by omega]

theorem gather_ok (h : Piece w xs n) (acc : List Bool) :
    gather xs (strip (follow w n)) acc =
      acc.reverse ++ (List.range xs.length).map (fun i => sight w (n+i)) := by
  induction xs generalizing n acc with
  | nil => simp [gather]
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := h.split
    rw [gather,hb,advance,front,ih hs,List.length_cons,List.range_succ_eq_map,List.map_cons,
      List.map_map,List.reverse_cons,List.append_assoc]
    have he : (fun i => sight w (n+1+i))=(fun i => sight w (n+i)) ∘ Nat.succ := by
      funext i;dsimp;rw [show n+1+i=n+(i+1) by omega]
    rw [he];rfl

theorem same_profile (w : List Bool) : project w=profile w := by
  have h : load w (Stencil.origin .east)=strip (follow w w.length) := by
    have hl := load_ok (origin w)
    rw [Nat.zero_add] at hl
    exact hl
  rw [project,h,gather_ok (again w)]
  simp only [List.reverse_nil,List.nil_append,profile]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,at_mark w (by omega)]

theorem size (w : List Bool) : (project w).length=w.length := by
  rw [same_profile,Gauge.size]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.load_ok
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.gather_ok
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.same_profile
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.size
