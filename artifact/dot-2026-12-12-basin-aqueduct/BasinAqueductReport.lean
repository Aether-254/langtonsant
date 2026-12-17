import BasinAqueductDensity

/-!
# Three matching inward peaks per occupied wall phase

All equalities concern actual cyclic phase counts, not realization
of any proposed configuration. A proper subset of residues admits
a disjoint run decomposition; complete occupancy is strictly dearer.
-/
namespace LangtonsAnt.Basin.Aqueduct
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {L H lo : Int} {T : Nat} {v : Point}

structure WallCost (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  run_price : ∀ c, c∈starts k (columns s q P k r) →
    charge (extent k (columns s q P k r) c) ≤ (share s q P k r d c).length
  cost : Tariff k (columns s q P k r) (phases s q P r 0).length
    (Lagoon.matching s q P k r d).length
  empty : columns s q P k r=[] → phases s q P r 0=[] ∧ Lagoon.matching s q P k r d=[]
  equality : (Lagoon.matching s q P k r d).length=3*(phases s q P r 0).length ↔
    ¬Full k (columns s q P k r) ∧ Exact s q P k r d

theorem wall (a : 0<k) (p : Profile s q P k r d) (t : Spit.Scored s q P k r d)
    (b : Cistern.Dimer s q P k r d) (w : Wall s q P k r lo) :
    WallCost s q P k r d := by
  have z := tariff a p t.singleton b w
  refine ⟨fun _ u => payment a p t.singleton b u,z,t.empty,?_⟩
  unfold Wall at w
  by_cases g : Full k (columns s q P k r)
  · have u := z.full g
    have e := (w.saturated a).mp g
    exact ⟨fun _ => by omega,fun j => False.elim (j.1 g)⟩
  rw [←w.card,(proper a p t.singleton b w.unique g).2]
  exact ⟨fun e => ⟨g,e⟩,And.right⟩

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    WallCost (run s T) q P k L 1 ∧ WallCost (run s T) q P k H (-1) := by
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  obtain ⟨i,j⟩ := Strand.physical h f p a x d e
  obtain ⟨t,z⟩ := Spit.physical h f p a x d e
  obtain ⟨b,c⟩ := Cistern.physical h f p a x d e
  exact ⟨wall a i t b u,wall a j z c w⟩

end LangtonsAnt.Basin.Aqueduct
