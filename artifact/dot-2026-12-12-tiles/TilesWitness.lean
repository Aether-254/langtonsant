import TilesBlank
import LedgerBuild

/-!
# Every selected marker is identified by a short color prefix

The constructed inputs all become standard. Their finite prefixes,
read at the common starting pose, determine all selected markers.
-/
namespace LangtonsAnt.Pigment.Tiles
open Ledger
set_option maxHeartbeats 0
variable {xs ys : List Bool} {n : Nat}

def latency (m c : Nat) := 12392+104*m+444*c
def exposed (m c : Nat) := 11953+104*m+444*c

theorem elapsed (xs : List Bool) : 12080+price (pad xs)=latency xs.length (xs.count true) := by
  simp [pad,price,latency]; omega

theorem standard (d : Facts) (xs : List Bool) :
    StandardHighwayFrom (initial xs).toState (latency xs.length (xs.count true)) (-2,-2) := by
  have q := ((ready xs).standard d).translate origin
  have r : addPoint origin bring=(0,0) := by decide
  rw [translate_add,r,translate_zero] at q
  rw [←elapsed]
  exact q.of_run

theorem covered (d : Facts) (l : exposed xs.length (xs.count true)≤n) :
    Covered (initial xs) n := by
  intro p m
  change p∈(cells (pad xs)).map (addPoint origin) at m
  obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,u,e⟩ := (ready xs).visited d a
  have c := elapsed xs
  refine ⟨12080+k,by unfold latency exposed at *;omega,?_⟩
  rw [translate_run,←run_add] at e
  have w := congrArg (addPoint origin) e
  change addPoint origin (addPoint bring _) = _ at w
  have r : addPoint origin bring=(0,0) := by decide
  rwa [←addPoint_assoc,r,zero_addPoint] at w

def sample (n : Nat) (xs : List Bool) := tape (initial xs).toState n

theorem inject (d : Facts) (l : xs.length=ys.length)
    (u : exposed xs.length (xs.count true)≤n) (v : exposed ys.length (ys.count true)≤n)
    (e : sample n xs=sample n ys) : xs=ys := by
  apply faithful l
  rcases Nat.le_total (initial xs).black.length (initial ys).black.length with a|a
  · exact (covered d v).fixed (markers ys).1 a rfl rfl (tape_eq.mp e)
  exact ((covered d u).fixed (markers xs).1 a rfl rfl (tape_eq.mp e.symm)).symm

#print axioms standard
#print axioms covered
#print axioms inject
end LangtonsAnt.Pigment.Tiles
