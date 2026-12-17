import BasinTailraceTight

/-!
# Nine four-band query times per extremal wall phase

Apply the actual matching account separately at each wall.
Only the sum requires a span of at least seven.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {L H : Int} {T : Nat} {v : Point}

def singles (s : State) (q : Bool) (P k : Nat) (L H : Int) :=
  (alone k (columns s q P k L)).length+(alone k (columns s q P k H)).length

structure Combined (s : State) (q : Bool) (P k : Nat) (L H : Int) : Prop where
  actual : 2*(edges s q P L H+Catchment.peaks s q P k L H)+
    3*runs s q P k L H+center s q P L H≤P+singles s q P k L H
  basic : 9*edges s q P L H+center s q P L H≤P
  runs_bound : 28*edges s q P L H+3*center s q P L H≤3*P+5*runs s q P k L H
  space : 33*edges s q P L H+3*center s q P L H≤3*P+10*k

theorem combined (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H)
    (a : WallCost s q P k L 1 L) (b : WallCost s q P k H (-1) (H-3)) :
    Combined s q P k L H := by
  obtain ⟨i,j,l,m⟩ := a.cost
  obtain ⟨t,u,x,y⟩ := b.cost
  have := Delta.partition w e
  constructor <;> simp only [edges,Catchment.peaks,runs,singles] <;> omega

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
  have l := wall a u i (lower m (X:=X) c (fun i hi => (e i hi).1))
  have z := wall a w j (upper m t (fun i hi => (e i hi).2))
  exact ⟨l,z,fun y => combined y e l z⟩

end LangtonsAnt.Basin.Tailrace
