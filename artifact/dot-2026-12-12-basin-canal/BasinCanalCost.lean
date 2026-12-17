import BasinCanalPair

/-!
# Strip away all unmatched peaks before applying Tide's stability

Use nonnegative counts throughout, with a separate proof of the
charge surviving subtraction. Exact coincidence means list
equality and pointwise matching, not just equality of sizes.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

def missed (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  (all s q P r d).length - (Lagoon.matching s q P k r d).length

theorem cover (s : State) (q : Bool) (P k : Nat) (r d : Int) :
    (Lagoon.matching s q P k r d).length + missed s q P k r d =
      (all s q P r d).length := Nat.add_sub_of_le (matched _ _ _ _ _ _)

theorem equal (h : missed s q P k r d=0) :
    Lagoon.matching s q P k r d=all s q P r d := by
  have t := cover s q P k r d
  rw [h,Nat.add_zero] at t
  exact List.filter_sublist.eq_of_length t

theorem stripped (a : 0<k) (w : Wall s q P k r lo) (b : Account s q P k r d lo) :
    missed s q P k r d ≤ (phases s q P lo 3).length ∧
    Tide.Cost k (phases s q P r 0).length ((phases s q P lo 3).length - missed s q P k r d)
      (columns s q P k r) := by
  dsimp only [Account] at b
  have v := cover s q P k r d
  have l := b.2
  refine ⟨by omega,?_⟩
  have h : Tide.invoice k (columns s q P k r) ≤
      (phases s q P lo 3).length - missed s q P k r d := by omega
  by_cases g : Full k (columns s q P k r)
  · have z : missed s q P k r d=0 := by unfold missed;rw [full a g,Nat.sub_self]
    rw [z,Nat.sub_zero] at h ⊢
    exact Tide.cost a w h
  have t := Tide.tally w.valid w.unique g
  have e := w.card
  have c := w.space
  exact ⟨h,by omega,by omega,by omega,by omega,by omega,fun _ => by omega⟩

structure Complete (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  triples : Tide.Triples s q P k r d
  count : (all s q P r d).length=3*(phases s q P r 0).length
  none : Lagoon.matching s q P k r d=all s q P r d
  used : ∀ i, i<P → rank s q i=r+2*d →
    ((run s i).pos.1-d)%(k:Int)∈columns s q P k r

structure WallCost (s : State) (q : Bool) (P k : Nat) (r d lo : Int) : Prop where
  actual : Account s q P k r d lo
  fits : missed s q P k r d ≤ (phases s q P lo 3).length
  price : Tide.Cost k (phases s q P r 0).length
    ((phases s q P lo 3).length - missed s q P k r d) (columns s q P k r)
  tight : 9*(phases s q P r 0).length=(phases s q P lo 3).length →
    Complete s q P k r d

theorem wall (a : 0<k) (w : Wall s q P k r lo) (z : Tide.WallCost s q P k r d lo)
    (b : Account s q P k r d lo) : WallCost s q P k r d lo := by
  obtain ⟨j,t⟩ := stripped a w b
  refine ⟨b,j,t,?_⟩
  intro e
  have h := z.tight e
  have u := t.errors
  have g := equal (show missed s q P k r d=0 by omega)
  refine ⟨h,by rw [←g];exact h.peaks,g,?_⟩
  intro i p l
  have v : i∈all s q P r d := Delta.low.mpr ⟨p,l⟩
  rw [←g] at v
  exact (Lagoon.member.mp v).2.2

end LangtonsAnt.Basin.Canal
