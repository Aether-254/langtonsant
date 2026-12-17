import BasinTideCost

/-!
# The cyclic estimate and its two-sided consequence

The upper wall uses the opposite matching offset. Adding
is valid precisely here under the disjointness hypothesis
L+7≤H. A tight budget requires the triple pattern on both
walls, which is not asserted to be realizable.
-/
namespace LangtonsAnt.Basin.Tide
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

variable {L H : Int} {T : Nat} {v : Point}

def excess (g : Nat → List Int → Nat) (s : State) (q : Bool) (P k : Nat) (L H : Int) :=
  g k (columns s q P k L) + g k (columns s q P k H)

structure Combined (s : State) (q : Bool) (P k : Nat) (L H : Int) : Prop where
  paid : excess invoice s q P k L H + center s q P L H ≤ P
  errors : 9*edges s q P L H + excess wrong s q P k L H + center s q P L H ≤ P
  stable : 27*edges s q P L H + excess strain s q P k L H + 3*center s q P L H ≤ 3*P
  runs_bound : 28*edges s q P L H+3*center s q P L H≤3*P+3*runs s q P k L H
  space : 31*edges s q P L H+3*center s q P L H≤3*P+6*k
  tight : 9*edges s q P L H + center s q P L H=P →
    Triples s q P k L 1 ∧ Triples s q P k H (-1)

theorem combined (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H)
    (a : WallCost s q P k L 1 L) (b : WallCost s q P k H (-1) (H-3)) :
    Combined s q P k L H := by
  obtain ⟨i,j,l,m,r,_,_⟩ := a.price
  obtain ⟨t,u,x,y,z,_,_⟩ := b.price
  have := Delta.partition w e
  constructor
  · unfold excess;omega
  · unfold excess edges;omega
  · unfold excess edges;omega
  · unfold runs edges;omega
  · unfold edges;omega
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
  obtain ⟨i,j,_⟩ := Tailrace.physical h f p a x d e
  have l := wall a u i (lower m (X:=X) c (fun i hi => (e i hi).1))
  have z := wall a w j (upper m t (fun i hi => (e i hi).2))
  exact ⟨l,z,fun y => combined y e l z⟩

end LangtonsAnt.Basin.Tide
