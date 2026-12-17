import BasinCatchmentOwner

/-!
# Summing the projected four-rank fences

Matching phases and occupied residues are apportioned by the same
cyclic starts. Each of their respective totals is exact before the
two charges and the two boundary times per run are combined.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem payment (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : c∈starts k (columns s q P k r)) :
    2*(extent k (columns s q P k r) c + (share s q P k r 1 c).length+1) ≤
        (pool s q P k r c).length := by
  have v := maximal (residues s q P h.speed r) u
  obtain ⟨x,e,w⟩ := halo h hc t v
  exact projection h e v.short w

theorem invoice (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    2*((v.map (extent k (columns s q P k r))).sum +
       (v.flatMap (share s q P k r 1)).length+v.length) ≤
    (v.flatMap (pool s q P k r)).length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have a := payment h hc t (u (List.mem_cons_self (a:=c)))
    have b := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons]
    omega

theorem proper (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (g : ¬Full k (columns s q P k r)) :
    2*((phases s q P r 0).length + (Lagoon.matching s q P k r 1).length+
       (starts k (columns s q P k r)).length) ≤
      (phases s q P r 3).length := by
  have a := residues s q P h.speed r
  have u := Estuary.distinct h t
  have v := (complete h.speed u g 1).length_eq
  have b : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  rw [←b,←total a u g,←v]
  exact Nat.le_trans (invoice h hc t _ (fun _ z => z)) (pooled a u)

end LangtonsAnt.Basin.Catchment
