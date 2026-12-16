import HarborPatch

/-!
# Two pre-read colors are the exact test

At a pivot obeying the past and freshness assumptions, matching
the new receiver on its first 93 observations already certifies
infinite read agreement.
-/
namespace LangtonsAnt.Pigment.Harbor
open Palette Ledger
open Bight (level view)
open Sill (Hinge On)
set_option maxHeartbeats 830000
variable {f g : FiniteState} {r : Direction} {o p : Point} {T i R : Nat}

def Clear (f : FiniteState) (T : Nat) (r : Direction) (o : Point) :=
  (view r o f.toState T).board (On 1)=false ∧
  (view r o f.toState T).board (On (-2))=false

def Echo (g : FiniteState) (T : Nat) (r : Direction) (o : Point) :=
  ∀ k, Fuse.Same (view r o g.toState T) starter.toState k

theorem Probe.needed (a : Probe) (z : Hinge f T r o)
    (v : Fuse.Same (view r o (add f r o).toState T) starter.toState 93) :
    Clear f T r o := by
  have q := (Fuse.cylinder (s:=view r o (add f r o).toState T)
    (t:=starter.toState) (copied z).1 (copied z).2).mp v
  have x := q 6 (by decide)
  have y := q 92 (by decide)
  rw [a.touches.1,line z] at x
  rw [a.touches.2.1,line z] at y
  exact ⟨x,y⟩

theorem Probe.launch (a : Probe) (z : Hinge f T r o)
    (b : 2*(radius f:Int)<Bight.level r o) (h : Clear f T r o) :
    Echo (add f r o) T r o := by
  intro k
  apply (Fuse.cylinder (s:=view r o (add f r o).toState T)
    (t:=starter.toState) (copied z).1 (copied z).2).mpr
  intro j _
  rcases (a.safe j).1.region with u|u|u|u
  · exact front z b u
  · rw [u,show (0,0)=On 0 by rfl,line z]
    exact z.pivot
  · rw [u,line z]
    exact h.1
  rw [u,line z]
  exact h.2

theorem Probe.exact (a : Probe) (z : Hinge f T r o)
    (b : 2*(radius f:Int)<Bight.level r o) :
    Echo (add f r o) T r o ↔ Clear f T r o :=
  ⟨fun e => a.needed z (e 93),a.launch z b⟩

theorem Probe.window (a : Probe) (z : Hinge f T r o)
    (b : 2*(radius f:Int)<Bight.level r o) :
    Fuse.Same (view r o (add f r o).toState T) starter.toState 93 ↔ Clear f T r o :=
  ⟨a.needed z,fun h => a.launch z b h 93⟩

#print axioms Probe.needed
#print axioms Probe.launch
#print axioms Probe.exact
#print axioms Probe.window
end LangtonsAnt.Pigment.Harbor
