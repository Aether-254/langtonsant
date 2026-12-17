import CapstanFront

/-!
# Opposite dirty projections consume disjoint active sites

The original ink list is filtered into disjoint strict sides.
Repeated projections from black sites in one column are
charged only once. The head's own column is free.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def right (U : Int) (ps : List Point) := ps.filter fun p => decide (U<p.1)
def left (U : Int) (ps : List Point) := ps.filter fun p => decide (p.1<U)

theorem partition (U : Int) (ps : List Point) :
    (right U ps).length+(left U ps).length≤ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    unfold right left at *
    simp only [List.filter_cons,List.length_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem cost (s : State) (N : Nat) : price s N≤(active s N).length := by
  have e : front s N ⊆ (right s.pos.1 (active s N)).map Prod.fst := by
    intro U h
    obtain ⟨⟨p,k,rfl⟩,y,_⟩ := front_iff.mp h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨k,decide_eq_true y⟩,rfl⟩
  have w : front (back s) N ⊆ (left s.pos.1 (active s N)).map (fun p => -p.1) := by
    intro U h
    obtain ⟨⟨p,k,rfl⟩,y,_⟩ := rear_iff.mp h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨k,decide_eq_true (by omega)⟩,rfl⟩
  have r := (show (front s N).Nodup from distinct _).length_le_of_subset e
  have l := (show (front (back s) N).Nodup from distinct _).length_le_of_subset w
  rw [List.length_map] at r l
  exact Nat.le_trans (Nat.add_le_add r l) (partition _ _)

#print axioms partition
#print axioms cost
end LangtonsAnt.Foreland.Capstan
