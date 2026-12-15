import TilesWitness
import GlossDictionary

/-!
# Sharp lower bounds for prefix counts

The truncated Pascal count is attainable as a lower bound after
linear overhead: V(m,C) distinct color prefixes with at most C
marks, at any observation length ≥ 11953+104m+444C.
-/
namespace LangtonsAnt.Pigment.Tiles
open Ledger Gloss
set_option maxHeartbeats 0
variable {m n C : Nat} {xs : List Bool}

def scripts (m C : Nat) := book (fun _ => false) m C
def words (n m C : Nat) := (scripts m C).map (sample n)

theorem lift {α β : Type} {f : α → β} {ps : List α}
    (d : ps.Nodup) (h : ∀ x∈ps, ∀ y∈ps, f x=f y → x=y) : (ps.map f).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons x ps ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    apply List.nodup_cons.mpr
    constructor
    · intro q
      obtain ⟨y,m,e⟩ := List.mem_map.mp q
      exact a ((h y (List.mem_cons_of_mem _ m) x List.mem_cons_self e) ▸ m)
    exact ih b (fun y r z t => h y (List.mem_cons_of_mem _ r) z (List.mem_cons_of_mem _ t))

theorem fits (h : xs∈scripts m C) (l : exposed m C≤n) :
    exposed xs.length (xs.count true)≤n := by
  have a := width h
  have b := true_le h
  unfold exposed at *
  omega

theorem many (d : Facts) (l : exposed m C≤n) :
    (words n m C).Nodup ∧ (words n m C).length=volume m C ∧
      ∀ t∈words n m C, ∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤C ∧
        f.pos=(0,0) ∧ f.dir=.north ∧ tape f.toState n=t ∧
        StandardHighwayFrom f.toState (latency m f.black.length) (-2,-2) := by
  refine ⟨lift (nodup _ m C) ?_, ?_,?_⟩
  · intro x hx y hy e
    exact Tiles.inject d ((width hx).trans (width hy).symm) (fits hx l) (fits hy l) e
  · rw [words,List.length_map,scripts,Gloss.length]
  intro t h
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,v⟩ := markers x
  refine ⟨initial x,u,by rw [v]; exact true_le r,rfl,rfl,rfl,?_⟩
  have b := standard d x
  rw [width r] at b
  rw [v]
  exact b

theorem attain (d : Facts) (l : exposed m C≤n) :
    volume m C≤(dictionary n C).length := by
  obtain ⟨a,b,c⟩ := many d l
  rw [←b]
  apply a.length_le_of_subset
  intro t h
  obtain ⟨f,_,u,_,_,e,_⟩ := c t h
  exact at_most.mpr ⟨f,u,e⟩

#print axioms many
#print axioms attain
end LangtonsAnt.Pigment.Tiles
