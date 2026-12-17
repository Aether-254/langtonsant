import BasinTidePayment

/-!
# Quantitative deviations from the three-contact pattern

The deviation of a run is its absolute distance in length
from three. Each unit consumes one third of an excess phase;
each exceptional run also consumes at least one whole phase.
-/
namespace LangtonsAnt.Basin.Tide
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

def gap (m : Nat) := m-3+(3-m)

def strain (k : Nat) (l : List Int) := ((widths k l).map gap).sum

def wrong (k : Nat) (l : List Int) :=
  ((widths k l).filter fun m => decide (m≠3)).length

theorem single (h : 1≤m) :
    27*m+gap m≤3*Mill.rate m ∧ 28*m≤3*Mill.rate m+3 ∧
    3≤m+gap m ∧ m≤3+gap m := by
  have s := Mill.charge h
  have t := Mill.nine h
  unfold gap
  split at t <;> omega

theorem sums (v : List Nat) (h : ∀ m, m∈v → 1≤m) :
    27*v.sum+(v.map gap).sum≤3*(v.map Mill.rate).sum ∧
    28*v.sum≤3*(v.map Mill.rate).sum+3*v.length ∧
    3*v.length≤v.sum+(v.map gap).sum ∧
    v.sum≤3*v.length+(v.map gap).sum ∧
    9*v.sum+(v.filter fun m => decide (m≠3)).length≤(v.map Mill.rate).sum := by
  induction v with
  | nil => simp
  | cons m v ih =>
    have t := h m (List.mem_cons_self)
    have a := single t
    have b := Mill.nine t
    have z := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
      decide_eq_true_eq]
    split
    · rw [List.length_cons]
      split at b <;> omega
    split at b <;> omega

theorem tally (h : Residues k l) (u : l.Nodup) (g : ¬Full k l) :
    27*l.length+strain k l≤3*invoice k l ∧
    28*l.length≤3*invoice k l+3*(starts k l).length ∧
    3*(starts k l).length≤l.length+strain k l ∧
    l.length≤3*(starts k l).length+strain k l ∧
    9*l.length+wrong k l≤invoice k l := by
  have pos (m : Nat) (e : m∈widths k l) : 1≤m := by
    obtain ⟨c,p,rfl⟩ := List.mem_map.mp e
    exact (maximal h p).pos
  have a := sums _ pos
  have c : (widths k l).length=(starts k l).length := List.length_map _
  rw [total h u g,c] at a
  exact a

theorem clean (h : wrong k l=0) (u : c∈starts k l) :
    extent k l c=3 := by
  apply Classical.byContradiction
  intro n
  have e : extent k l c ∈ (widths k l).filter (fun m => decide (m≠3)) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,u,rfl⟩,decide_eq_true n⟩
  unfold wrong at h
  rw [List.length_eq_zero_iff.mp h] at e
  exact List.not_mem_nil e

end LangtonsAnt.Basin.Tide
