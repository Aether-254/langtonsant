import BasinStrandTurn

/-!
# Direct local costs in a diagonal period

These estimates apply to a specified cyclic consecutive block.
The projection uses the original x coordinates, with opposite
one-unit offsets at the two walls.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

variable {L H : Int} {T : Nat} {v : Point}

theorem Profile.single (p : Profile s q P k r d) (a : 0<k)
    (u : c%(k:Int)∈columns s q P k r) : 2≤(bill s q P k r d c 1).length := by
  have w : Block k (columns s q P k r) c 1 := by
    intro t b z
    rw [show t=c by omega]
    exact u
  exact p.plain _ _ (by decide) a w

theorem Profile.wrap_pair (p : Profile s q P k r d) (a : 2≤k)
    (w : (k:Int)-1∈columns s q P k r) (u : 0∈columns s q P k r) :
    5≤(bill s q P k r d ((k:Int)-1) 2).length := by
  have v : Block k (columns s q P k r) ((k:Int)-1) 2 := by
    intro t b z
    rcases show t=(k:Int)-1 ∨ t=k by omega with e|e
    · rw [e,Int.emod_eq_of_lt (by omega) (by omega)]
      exact w
    rw [e,Int.emod_self]
    exact u
  exact p.plain _ _ (by decide) a v

theorem Profile.covered (p : Profile s q P k r d) (a : 0<k)
    (u : Full k (columns s q P k r)) :
    11*k≤3*(phases s q P (r+2*d) 0).length := by
  have v := p.solid 0 ((whole k _ a).mpr u)
  rwa [block_filter _ _ _ a] at v

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Profile (run s T) q P k L 1 ∧ Profile (run s T) q P k H (-1) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  exact ⟨lower m (X:=X) c (fun i hi => (e i hi).1),
    upper m t (fun i hi => (e i hi).2)⟩

end LangtonsAnt.Basin.Strand
