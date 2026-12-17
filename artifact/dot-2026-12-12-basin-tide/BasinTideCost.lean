import BasinTideStrain

/-!
# Full occupancy, proper occupancy, and the remaining equality case

Full occupancy is charged by Estuary, not by a fictitious
nonwrapping run of length k. The empty set has no starts.
-/
namespace LangtonsAnt.Basin.Tide
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

structure Cost (k A B : Nat) (l : List Int) : Prop where
  paid : invoice k l≤B
  errors : 9*A+wrong k l≤B
  stable : 27*A+strain k l≤3*B
  runs : 28*A≤3*B+3*(starts k l).length
  space : 31*A≤3*B+3*k
  short : 3*(starts k l).length≤A+strain k l
  long : ¬Full k l → A≤3*(starts k l).length+strain k l

theorem cost {A B : Nat} (a : 0<k) (w : Price k A B l) (b : invoice k l≤B) :
    Cost k A B l := by
  have c := w.space
  by_cases g : Full k l
  · have t := w.solid a g
    have e := (w.saturated a).mp g
    have h := List.length_eq_zero_iff.mp (w.zero.mpr (.inr g))
    have z : strain k l=0 ∧ wrong k l=0 := by simp [strain,wrong,widths,h]
    rw [h,List.length_nil] at c
    have s := w.zero.mpr (.inr g)
    exact ⟨b,by omega,by omega,by omega,by omega,by omega,fun ng => (ng g).elim⟩
  have u := tally w.valid w.unique g
  have i := w.card
  exact ⟨b,by omega,by omega,by omega,by omega,by omega,fun _ => by omega⟩

structure Triples (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  proper : ¬Full k (columns s q P k r)
  exactRuns : ∀ c, c∈starts k (columns s q P k r) →
    extent k (columns s q P k r) c=3 ∧ (share s q P k r d c).length=9
  wall : (phases s q P r 0).length=3*(starts k (columns s q P k r)).length
  peaks : (Lagoon.matching s q P k r d).length=3*(phases s q P r 0).length
  room : 4*(phases s q P r 0).length≤3*k

structure WallCost (s : State) (q : Bool) (P k : Nat) (r d lo : Int) : Prop where
  price : Cost k (phases s q P r 0).length (phases s q P lo 3).length (columns s q P k r)
  tight : 9*(phases s q P r 0).length=(phases s q P lo 3).length →
    Triples s q P k r d

theorem wall (a : 0<k) (w : Wall s q P k r lo) (z : Tailrace.WallCost s q P k r d lo)
    (b : invoice k (columns s q P k r) ≤ (phases s q P lo 3).length) :
    WallCost s q P k r d lo := by
  have u := cost a w b
  refine ⟨u,?_⟩
  intro e
  obtain ⟨g,h,_⟩ := z.equality e
  obtain ⟨_,j,v,_⟩ := z.tight a w e
  have j1 := u.short
  have j2 := u.long g
  have t := u.stable
  have i := u.errors
  have q0 : wrong k (columns s q P k r)=0 := by omega
  have := w.space
  refine ⟨g,?_,by omega,by omega,by omega⟩
  intro c hc
  have len := clean q0 hc
  have p := h c hc
  unfold Tailrace.credit Tailrace.Close at p
  omega

end LangtonsAnt.Basin.Tide
