import BasinDockFive

/-!
# Lifting both missing neighbors of a true cyclic dimer

We lift a complete two-site interval. An arbitrary pair selected
from a larger block would not supply both absent neighbors.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

open Delta Estuary Strand
variable {s : State} {q : Bool} {x y r c X : Int} {i j n P k : Nat} {l : List Int}

def Twin (k : Nat) (l : List Int) (c : Int) :=
  Block k l c 2 ∧ (c-1)%(k:Int)∉l ∧ (c+2)%(k:Int)∉l

theorem Twin.turn (h : Residues k l) (u : Twin k l c) (r : Int) :
    Twin k (l.map (relabel k r)) (c-r) := by
  refine ⟨u.1.relabelled r,?_,?_⟩
  · rw [show (c-r-1)%(k:Int)=relabel k r (c-1) by
        rw [relabel,show c-r-1=c-1-r by omega],Estuary.normalized h]
    exact u.2.1
  rw [show (c-r+2)%(k:Int)=relabel k r (c+2) by
      rw [relabel,show c-r+2=c+2-r by omega],Estuary.normalized h]
  exact u.2.2

theorem line (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : Twin k (columns s q P k r) c) :
    ∃ x : Int, x%(k:Int)=c%(k:Int) ∧ Line s q x r 2 := by
  obtain ⟨x,e,g⟩ := Strand.lift h hc t u.1
  refine ⟨x,e,g.chain,?_,?_,missing t (by omega),missing t (by omega)⟩
  · apply Spit.absent h u.2.1
    rw [Int.sub_emod,e,←Int.sub_emod]
  apply Spit.absent h u.2.2
  rw [show (↑(2:Nat):Int)=2 from rfl,Int.add_emod,e,←Int.add_emod]

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) (a : 2≤k)
    (u : Twin k (columns s q P k r) c)
    (p : (Strand.bill s q P k r 1 c 2).length≤5) :
    ∃ x n, x%(k:Int)=c%(k:Int) ∧ Timed s q r x q n := by
  obtain ⟨x,v,g⟩ := line h hc (h.floor e) u
  have t : ¬Row s q (x+1) (r+2) 2 6 := by
    intro z
    have := projected h a v z
    omega
  obtain ⟨n,b⟩ := five g t
  exact ⟨x,n,v,b⟩

theorem turned_x (s : State) (q : Bool) (i : Nat) :
    (run (rotateState (Grid.roll q) s) i).pos.1=(run s i).pos.1-rank s q i := by
  rw [rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1,rank,height]
  omega

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) (a : 2≤k)
    (u : Twin k (columns s q P k r) c)
    (p : (Strand.bill s q P k r (-1) c 2).length≤5) :
    ∃ x n, x%(k:Int)=c%(k:Int) ∧ Timed s q r x (!q) n := by
  obtain ⟨X,_,w⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have z (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have t : Twin k (columns (rotateState (Grid.roll q) s) (!q) P k (-r)) (c-r) := by
    rw [turn_columns]
    exact u.turn (residues s q P h.speed r) r
  rw [←shift_bill] at p
  obtain ⟨x,n,g,b,j,l,v⟩ := lower h.turned (X:=X) w z a t p
  simp only [rank_turned] at j l
  unfold Pattern at b
  rw [show readColor (rotateState (Grid.roll q) s)=readColor s from
    funext (rotate_readColor _ _)] at b
  rw [turned_x,turned_x] at v
  refine ⟨x+r,n,?_,b,by omega,by omega,?_⟩
  · rw [Int.add_emod,g,←Int.add_emod,show c-r+r=c by omega]
  unfold Order at v ⊢
  split <;> split at v <;> first | contradiction | omega

end LangtonsAnt.Basin.Dock
