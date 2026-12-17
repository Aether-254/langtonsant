import BasinSpitTurn

/-!
# Each isolated residue pays one more than the rounded strand price
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem run_price (a : 0<k) (p : Profile s q P k r d) (t : Three s q P k r d)
    (u : c∈starts k (columns s q P k r)) :
    Dike.peaks (extent k (columns s q P k r) c) +
      (if (c+1)%(k:Int)∉columns s q P k r then 1 else 0) ≤
    (share s q P k r d c).length := by
  have v := maximal (residues s q P a r) u
  split
  · rename_i z
    have b := t.single a (List.mem_filter.mpr ⟨u,decide_eq_true z⟩)
    unfold share
    rw [(isolated v).mpr z]
    exact b
  rw [Nat.add_zero]
  exact p.plain _ _ v.pos (Nat.le_of_lt v.short) v.slab

theorem bill (a : 0<k) (p : Profile s q P k r d) (t : Three s q P k r d)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    ((v.map (extent k (columns s q P k r))).map Dike.peaks).sum +
      (v.filter fun c => decide ((c+1)%(k:Int)∉columns s q P k r)).length ≤
    (v.flatMap (share s q P k r d)).length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have h := run_price a p t (u (List.mem_cons_self (a:=c)))
    have b := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.filter_cons,decide_eq_true_eq]
    split
    · rename_i z
      rw [ite_eq_left z] at h
      rw [List.length_cons]
      omega
    rename_i z
    rw [ite_eq_right z] at h
    omega

theorem proper (a : 0<k) (p : Profile s q P k r d) (t : Three s q P k r d)
    (u : (columns s q P k r).Nodup) (g : ¬Full k (columns s q P k r)) :
    ((widths k (columns s q P k r)).map Dike.peaks).sum +
      (alone k (columns s q P k r)).length ≤
    (Lagoon.matching s q P k r d).length := by
  rw [←(complete a u g d).length_eq]
  exact bill a p t _ (fun _ z => z)

end LangtonsAnt.Basin.Spit
