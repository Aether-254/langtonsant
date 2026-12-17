import BasinSpitMissing

/-!
# Both neighboring gaps survive the change of frame
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem Free.turn (h : Residues k l) (u : Free k l c) (r : Int) :
    Free k (l.map (relabel k r)) (c-r) := by
  refine ⟨u.1.relabelled r,?_,?_⟩
  · rw [show (c-r-1)%(k:Int)=relabel k r (c-1) by
        rw [relabel,show c-r-1=c-1-r by omega],Estuary.normalized h]
    exact u.2.1
  rw [show (c-r+1)%(k:Int)=relabel k r (c+1) by
      rw [relabel,show c-r+1=c+1-r by omega],Estuary.normalized h]
  exact u.2.2

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Three s q P k r (-1) := by
  obtain ⟨X,_,w⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have z (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  intro c u
  rw [←shift_bill]
  apply lower h.turned (X:=X) w z
  rw [turn_columns]
  exact u.turn (residues s q P h.speed r) r

theorem Three.single (p : Three s q P k r d) (a : 0<k)
    (u : c∈alone k (columns s q P k r)) :
    3≤(Strand.bill s q P k r d c 1).length := by
  obtain ⟨t,v,w⟩ := alone_mem.mp u
  have b := residues s q P a r _ t
  apply p c
  refine ⟨?_,v,w⟩
  intro x l h
  rw [show x=c by omega,Int.emod_eq_of_lt b.1 b.2]
  exact t

end LangtonsAnt.Basin.Spit
