import BasinTailraceArithmetic

/-!
# Cyclic ledger for a non-full wall

The matching lists are disjoint by Shoal.complete. The singleton
correction is counted from the actual successor-residue predicate.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

structure Ledger (A Z R S : Nat) (Q : Prop) : Prop where
  floor : 9*A+S≤2*(A+Z)+3*R
  dense : 28*A+3*S≤6*(A+Z)+14*R
  tight : 9*A+S=2*(A+Z)+3*R ↔ Q

theorem ledger (w : Aqueduct.WallCost s q P k r d) (a : 0<k)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    Ledger (v.map (extent k (columns s q P k r))).sum
      (v.flatMap (share s q P k r d)).length v.length
      (v.filter fun c => decide ((c+1)%(k:Int)∉columns s q P k r)).length
      (∀ c, c∈v → credit s q P k r d c) := by
  induction v with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0,by simp⟩
  | cons c v ih =>
    obtain ⟨p,g,z⟩ := each w a (u (List.mem_cons_self (a:=c)))
    obtain ⟨b,h,e⟩ := ih (fun _ m => u (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,List.filter_cons,decide_eq_true_eq,List.forall_mem_cons]
    rw [←z,←e]
    split
    · rename_i f
      rw [ite_eq_left f] at p g
      rw [List.length_cons]
      exact ⟨by omega,by omega,by omega⟩
    rename_i f
    rw [ite_eq_right f] at p g
    exact ⟨by omega,by omega,by omega⟩

theorem proper (w : Aqueduct.WallCost s q P k r d) (a : 0<k)
    (u : (columns s q P k r).Nodup) (g : ¬Full k (columns s q P k r)) :
    Ledger (phases s q P r 0).length (Lagoon.matching s q P k r d).length
      (starts k (columns s q P k r)).length (alone k (columns s q P k r)).length
      (Trim s q P k r d) := by
  have p : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  rw [←p,←Shoal.total (residues s q P a r) u g,←(complete a u g d).length_eq]
  exact ledger w a _ (fun _ z => z)

end LangtonsAnt.Basin.Tailrace
