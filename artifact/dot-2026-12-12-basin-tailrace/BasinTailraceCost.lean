import BasinTailraceLedger

/-!
# Both occupancy regimes give nine times per wall phase

Full occupancy is strictly above the lower bound by the independent
Estuary inequality. On proper subsets, equality forces every run to
have the indicated size and exact bill.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {lo : Int}

structure Cost (k A Z R S B : Nat) : Prop where
  actual : 2*(A+Z)+3*R≤B+S
  basic : 9*A≤B
  runs : 28*A≤3*B+5*R
  space : 33*A≤3*B+5*k

structure WallCost (s : State) (q : Bool) (P k : Nat) (r d lo : Int) : Prop where
  cost : Cost k (phases s q P r 0).length (Lagoon.matching s q P k r d).length
    (starts k (columns s q P k r)).length (alone k (columns s q P k r)).length
    (phases s q P lo 3).length
  equality : 9*(phases s q P r 0).length=(phases s q P lo 3).length →
    ¬Full k (columns s q P k r) ∧ Trim s q P k r d ∧
    2*((phases s q P r 0).length+(Lagoon.matching s q P k r d).length)+
      3*(starts k (columns s q P k r)).length =
        (phases s q P lo 3).length+(alone k (columns s q P k r)).length

theorem wall (a : 0<k) (w : Estuary.Wall s q P k r lo)
    (v : Aqueduct.WallCost s q P k r d) (b : Account s q P k r d lo) :
    WallCost s q P k r d lo := by
  unfold Estuary.Wall at w
  unfold Account at b
  have c := w.space
  by_cases g : Full k (columns s q P k r)
  · have t := w.solid a g
    have e := (w.saturated a).mp g
    exact ⟨⟨b,by omega,by omega,by omega⟩,fun _ => by omega⟩
  obtain ⟨i,j,y⟩ := proper v a w.unique g
  exact ⟨⟨b,by omega,by omega,by omega⟩,fun _ => ⟨g,y.mp (by omega),by omega⟩⟩

end LangtonsAnt.Basin.Tailrace
