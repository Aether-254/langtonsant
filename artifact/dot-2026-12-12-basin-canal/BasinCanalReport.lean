import BasinCanalCost

/-!
# A surcharge for every unmatched inward phase, on both walls

Even contacts and all peaks are explicitly disjoint from the
per-run payments here. There is no trimer attainment assertion.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

variable {L H : Int} {T : Nat} {v : Point}

def layers (s : State) (q : Bool) (P : Nat) (L H : Int) :=
  (all s q P L 1).length + (all s q P H (-1)).length

def unpaired (s : State) (q : Bool) (P k : Nat) (L H : Int) :=
  missed s q P k L 1 + missed s q P k H (-1)

structure Combined (s : State) (q : Bool) (P k : Nat) (L H : Int) : Prop where
  actual : 2*edges s q P L H+layers s q P L H+Catchment.peaks s q P k L H+
    3*runs s q P k L H+center s q P L H≤P+Tailrace.singles s q P k L H
  paid : Tide.excess Tide.invoice s q P k L H + center s q P L H + unpaired s q P k L H ≤ P
  errors : 9*edges s q P L H + Tide.excess Tide.wrong s q P k L H + center s q P L H + unpaired s q P k L H ≤ P
  stable : 27*edges s q P L H + Tide.excess Tide.strain s q P k L H + 3*center s q P L H+3*unpaired s q P k L H ≤ 3*P
  runs_bound : 28*edges s q P L H+3*center s q P L H+3*unpaired s q P k L H≤3*P+3*runs s q P k L H
  space : 31*edges s q P L H+3*center s q P L H+3*unpaired s q P k L H≤3*P+6*k
  tight : 9*edges s q P L H + center s q P L H=P →
    Complete s q P k L 1 ∧ Complete s q P k H (-1)

theorem combined (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H)
    (a : WallCost s q P k L 1 L) (b : WallCost s q P k H (-1) (H-3)) :
    Combined s q P k L H := by
  obtain ⟨i,j,l,m,r,_,_⟩ := a.price
  obtain ⟨t,u,x,y,z,_,_⟩ := b.price
  have i1 := a.fits
  have i2 := b.fits
  have := Delta.partition w e
  constructor
  · have c := a.actual
    have d := b.actual
    unfold Account at c d
    unfold edges layers Catchment.peaks runs Tailrace.singles
    omega
  · unfold Tide.excess unpaired;omega
  · unfold Tide.excess edges unpaired;omega
  · unfold Tide.excess edges unpaired;omega
  · unfold runs edges unpaired;omega
  · unfold edges unpaired;omega
  intro g
  unfold edges at g
  exact ⟨a.tight (by omega),b.tight (by omega)⟩

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    WallCost (run s T) q P k L 1 L ∧ WallCost (run s T) q P k H (-1) (H-3) ∧
    (L+7≤H → Combined (run s T) q P k L H) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  obtain ⟨i,j,_⟩ := Tide.physical h f p a x d e
  have l := wall a u i (lower m (X:=X) c (fun i hi => (e i hi).1))
  have z := wall a w j (upper m t (fun i hi => (e i hi).2))
  exact ⟨l,z,fun y => combined y e l z⟩

end LangtonsAnt.Basin.Canal
