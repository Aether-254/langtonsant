import BasinStrandReport

/-!
# Exact lengths of the cyclic runs

At a selected start, the first missing forward residue occurs
strictly before k because its predecessor is absent. All functions
here are finite and executable; a full circle has no starts.
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

def spaces (k : Nat) (l : List Int) (c : Int) :=
  (List.range k).filter fun i : Nat => decide ((c+i)%(k:Int)∉l)

def extent (k : Nat) (l : List Int) (c : Int) := (spaces k l c).headD k

def widths (k : Nat) (l : List Int) := (starts k l).map (extent k l)

structure Maximal (k : Nat) (l : List Int) (c : Int) (m : Nat) : Prop where
  first : c∈starts k l
  pos : 1≤m
  short : m<k
  slab : Block k l c m
  gap : (c+m)%(k:Int)∉l

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

theorem gap_mem : i∈spaces k l c ↔ i<k ∧ (c+i)%(k:Int)∉l := by
  simp only [spaces,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem maximal (h : Residues k l) (u : c∈starts k l) :
    Maximal k l c (extent k l c) := by
  obtain ⟨w,v⟩ := start_mem.mp u
  have b := h c w
  have near : (k-1:Nat)∈spaces k l c := by
    rw [gap_mem]
    refine ⟨by omega,?_⟩
    rw [show c+↑(k-1:Nat)=c-1+1*k by omega,Int.add_mul_emod_self_right]
    exact v
  have a : (spaces k l c).Pairwise (fun i j => i<j) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  unfold extent
  cases e : spaces k l c with
  | nil => rw [e] at near;contradiction
  | cons m t =>
    rw [List.headD_cons]
    have p := gap_mem.mp (show m∈spaces k l c by rw [e];exact List.mem_cons_self)
    rw [e,List.pairwise_cons] at a
    have pos : 1≤m := by
      by_cases z : m=0
      · have ce : c%(k:Int)∈l := by rw [Int.emod_eq_of_lt b.1 b.2];exact w
        exact False.elim (p.2 (by simpa [z] using ce))
      omega
    refine ⟨u,pos,p.1,?_,p.2⟩
    intro x lx ux
    apply Classical.byContradiction
    intro n
    have f : (x-c).toNat∈spaces k l c := gap_mem.mpr
      ⟨by omega,by rw [show c+↑(x-c).toNat=x by omega];exact n⟩
    rw [e,List.mem_cons] at f
    rcases f with f|f
    · omega
    have := a.1 _ f
    omega

theorem isolated (u : Maximal k l c m) :
    m=1 ↔ (c+1)%(k:Int)∉l := by
  constructor
  · rintro rfl;exact u.gap
  intro v
  have := u.pos
  apply Nat.le_antisymm _ u.pos
  apply Nat.le_of_not_gt
  intro t
  exact v (u.slab _ (by omega) (by omega))

end LangtonsAnt.Basin.Shoal
