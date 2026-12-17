import BasinEstuarySlab

/-!
# Upper-wall residue labels

On rank r the rotated column is x−r. Hence the quarter turn
preserves cyclic runs, though not necessarily their labels.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

def relabel (k : Nat) (r x : Int) := (x-r)%(k:Int)

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem reduced (k : Nat) (r x : Int) : relabel k r (x%(k:Int))=relabel k r x := by
  unfold relabel
  rw [Int.sub_emod (x%(k:Int)),Int.emod_emod,←Int.sub_emod]

theorem normalized (h : Residues k l) (x r : Int) :
    relabel k r x ∈ l.map (relabel k r) ↔ x%(k:Int)∈l := by
  constructor
  · intro e
    obtain ⟨y,m,t⟩ := List.mem_map.mp e
    have u : y%(k:Int)=x%(k:Int) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show y-x=y-r-(x-r) by omega]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp t
    rw [←u,Int.emod_eq_of_lt (h _ m).1 (h _ m).2]
    exact m
  · exact fun p => List.mem_map.mpr ⟨_,p,reduced k r x⟩

theorem turn_starts (h : Residues k l) (r : Int) :
    starts k (l.map (relabel k r)) = (starts k l).map (relabel k r) := by
  unfold starts
  rw [List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro x _
  have e : prior k (relabel k r x) = relabel k r (x-1) := by
    unfold relabel
    rw [prior_reduce,prior,show x-r-1=x-1-r by omega]
  simp only [Function.comp_def,e,normalized h]
  rfl

theorem turn_columns (s : State) (q : Bool) (P k : Nat) (r : Int) :
    columns (rotateState (Grid.roll q) s) (!q) P k (-r) =
      (columns s q P k r).map (relabel k r) := by
  unfold columns
  rw [turn_phases,Int.sub_zero,List.map_map]
  apply List.map_congr_left
  intro i hi
  have t := (low.mp hi).2
  unfold rank height at t
  rw [rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1,Function.comp_def,reduced]
  rw [show -sign q (run s i).pos.2=(run s i).pos.1-r by omega]
  rfl

theorem original {f : Int → Int} (h : (l.map f).Nodup) : l.Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h
  exact h.imp (fun v e => v (congrArg f e))

end LangtonsAnt.Basin.Estuary
