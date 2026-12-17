import BasinCatchmentCost

/-!
# Four-rank cyclic pressure on translating diagonals

The single-wall statements do not presume the walls are far
apart. The joint sum uses a separate separation hypothesis,
including the adjacent four-rank windows at span seven.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {L H lo : Int} {T : Nat} {v : Point}

structure WallCost (s : State) (q : Bool) (P k : Nat) (r d lo : Int) : Prop where
  cost : Meter s q P k r d lo
  equality : 26*(phases s q P r 0).length=3*(phases s q P lo 3).length →
    ¬Full k (columns s q P k r) ∧
    ∀ c, c∈starts k (columns s q P k r) →
      extent k (columns s q P k r) c=3 ∧ (Strand.bill s q P k r d c 3).length=9

def peaks (s : State) (q : Bool) (P k : Nat) (L H : Int) :=
  (Lagoon.matching s q P k L 1).length + (Lagoon.matching s q P k H (-1)).length

structure Combined (s : State) (q : Bool) (P k : Nat) (L H : Int) : Prop where
  actual : 2*(edges s q P L H+peaks s q P k L H+runs s q P k L H)+center s q P L H≤P
  starts : 8*edges s q P L H+2*runs s q P k L H+center s q P L H≤P
  dense : 9*edges s q P L H+center s q P L H≤P+runs s q P k L H
  space : 10*edges s q P L H+center s q P L H≤P+2*k
  basic : 26*edges s q P L H+3*center s q P L H≤3*P

theorem wall (u : Account s q P k r d lo) (t : Aqueduct.WallCost s q P k r d)
    (w : Wall s q P k r lo) : WallCost s q P k r d lo :=
  ⟨cost u t,rigidity w t (cost u t)⟩

theorem combined (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H)
    (a : WallCost s q P k L 1 L) (b : WallCost s q P k H (-1) (H-3)) :
    Combined s q P k L H := by
  obtain ⟨i,j,l,m,n,_⟩ := a.cost
  obtain ⟨t,u,x,y,z,_⟩ := b.cost
  have := Delta.partition w e
  constructor <;> simp only [edges,peaks,runs] <;> omega

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    WallCost (run s T) q P k L 1 L ∧ WallCost (run s T) q P k H (-1) (H-3) ∧
    (L+7≤H → Combined (run s T) q P k L H) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  obtain ⟨i,j⟩ := Aqueduct.physical h f p a x d e
  have l := wall (lower m (X:=X) c (fun i hi => (e i hi).1)) i u
  have z := wall (upper m t (fun i hi => (e i hi).2)) j w
  exact ⟨l,z,fun y => combined y e l z⟩

end LangtonsAnt.Basin.Catchment
