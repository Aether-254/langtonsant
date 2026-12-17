import BasinTailraceLift

/-!
# Exact cyclic account with one reduction per genuine singleton

Distinct Catchment pools remain disjoint. The full case has
no starts and uses the independent cyclic successor proof.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def Account (s : State) (q : Bool) (P k : Nat) (r d lo : Int) :=
  2*((phases s q P r 0).length + (Lagoon.matching s q P k r d).length)+
    3*(starts k (columns s q P k r)).length ≤
      (phases s q P lo 3).length+(alone k (columns s q P k r)).length

theorem invoice (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    2*((v.map (extent k (columns s q P k r))).sum +
       (v.flatMap (share s q P k r 1)).length) + 3*v.length ≤
    (v.flatMap (Catchment.pool s q P k r)).length +
      (v.filter fun c => decide ((c+1)%(k:Int)∉columns s q P k r)).length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have a := payment h hc t (u (List.mem_cons_self (a:=c)))
    have b := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,List.filter_cons,decide_eq_true_eq]
    split
    · rename_i e
      rw [ite_eq_left e] at a
      rw [List.length_cons]
      omega
    rename_i e
    rw [ite_eq_right e] at a
    omega

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Account s q P k r 1 r := by
  have t := h.floor e
  have a := residues s q P h.speed r
  have u := Estuary.distinct h t
  unfold Account
  by_cases g : Full k (columns s q P k r)
  · have w := Estuary.lower h hc e
    unfold Estuary.Wall at w
    rw [w.zero.mpr (.inr g),Nat.mul_zero,Nat.add_zero]
    exact Nat.le_trans (Catchment.paired h t) (Nat.le_add_right _ _)
  have v := (complete h.speed u g 1).length_eq
  have b : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  rw [←b,←total a u g,←v]
  exact Nat.le_trans (invoice h hc t _ (fun _ z => z))
    (Nat.add_le_add_right (Catchment.pooled a u) _)

theorem turn_alone (h : Residues k l) (r : Int) :
    alone k (l.map (relabel k r)) = (alone k l).map (relabel k r) := by
  unfold alone
  rw [turn_starts h,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro c _
  have e : (relabel k r c+1)%(k:Int) = relabel k r (c+1) := by
    unfold relabel
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show c-r+1=c+1-r by omega]
  simp only [Function.comp_def,e,Estuary.normalized h]

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Account s q P k r (-1) (r-3) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  unfold Account at p
  have valid := residues s q P h.speed r
  rw [turn_phases,Int.sub_zero,turn_columns,turn_starts valid,List.length_map,
    Lagoon.turn_matching _ _ _ h.speed,turn_phases,turn_alone valid,List.length_map] at p
  exact p

end LangtonsAnt.Basin.Tailrace
