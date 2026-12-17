import BasinCisternLift

/-!
# Both diagonal wall orientations charge six phases per true dimer

The two columns are a maximal run in the complete wall occupancy,
not just two adjacent elements of an arbitrary sublist.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

open Delta Estuary Strand
variable {s : State} {q : Bool} {x y r c X d : Int} {i j n P k m : Nat} {l : List Int}

variable {T : Nat} {v : Point} {L H : Int}

def Dimer (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  ∀ c, Shoal.Maximal k (columns s q P k r) c 2 →
    6≤(Strand.bill s q P k r d c 2).length

theorem dimer
    (u : ∀ c, 2≤k → Twin k (columns s q P k r) c →
      6≤(Strand.bill s q P k r d c 2).length) :
    Dimer s q P k r d := by
  intro c b
  exact u c (Nat.le_of_lt b.short) ⟨b.slab,(start_mem.mp b.first).2,b.gap⟩

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Dimer (run s T) q P k L 1 ∧ Dimer (run s T) q P k H (-1) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  exact ⟨dimer (fun _ => lower m (X:=X) c (fun i hi => (e i hi).1)),
    dimer (fun _ => upper m t (fun i hi => (e i hi).2))⟩

end LangtonsAnt.Basin.Cistern
