import BasinShoalPhase

/-!
# Keeping the rounding terms for each run

Three times the peak price of a maximal run, plus seven, is
eleven times its width plus a residue-dependent bonus. In
particular a singleton run always contributes an extra two.
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

def rebate (m : Nat) := if m%3=1 then 2 else if m%3=0 then 1 else 0

def bonus (k : Nat) (l : List Int) := ((widths k l).map rebate).sum

def alone (k : Nat) (l : List Int) :=
  (starts k l).filter fun c => decide ((c+1)%(k:Int)∉l)

def price (k : Nat) (l : List Int) :=
  if l.length=k then (11*k+2)/3 else ((widths k l).map Dike.peaks).sum

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

theorem alone_mem : c∈alone k l ↔
    c∈l ∧ (c-1)%(k:Int)∉l ∧ (c+1)%(k:Int)∉l := by
  simp only [alone,List.mem_filter,start_mem,prior,decide_eq_true_eq,and_assoc]

theorem exact_line (u : 1≤m) :
    3*Dike.peaks m + 7=11*m+rebate m := by
  unfold Dike.peaks rebate
  split
  · omega
  split <;> omega

theorem exact_list (v : List Nat) (p : ∀ i, i∈v → 1≤i) :
    3*(v.map Dike.peaks).sum+7*v.length=11*v.sum+(v.map rebate).sum := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    have u := exact_line (p _ List.mem_cons_self)
    have t := ih (fun j e => p _ (List.mem_cons_of_mem i e))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem exact_rebate (h : Residues k l) (u : l.Nodup) (g : ¬Full k l) :
    3*((widths k l).map Dike.peaks).sum+7*(starts k l).length =
      11*l.length + bonus k l := by
  have p (i : Nat) (a : i∈widths k l) : 1≤i := by
    obtain ⟨_,e,rfl⟩ := List.mem_map.mp a
    exact (maximal h e).pos
  have t := exact_list _ p
  rw [total h u g,show (widths k l).length=(starts k l).length from List.length_map _] at t
  exact t

theorem alone_le (h : Residues k l) :
    2*(alone k l).length ≤ bonus k l := by
  let g := fun c : Int => decide ((c+1)%(k:Int)∉l)
  suffices aux : ∀ v : List Int, v⊆starts k l →
      2*(v.filter g).length ≤ ((v.map (extent k l)).map rebate).sum from
    aux (starts k l) (fun _ a => a)
  intro v sub
  induction v with
  | nil => exact Nat.le_refl _
  | cons c v ih =>
    have t := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
    have p := maximal h (sub (List.mem_cons_self (a:=c)))
    rw [List.filter_cons,List.map_cons,List.map_cons,List.sum_cons]
    split
    · rename_i b
      have z := (isolated p).mpr (of_decide_eq_true b)
      rw [z,show rebate 1=2 from rfl,List.length_cons]
      omega
    omega

end LangtonsAnt.Basin.Shoal
