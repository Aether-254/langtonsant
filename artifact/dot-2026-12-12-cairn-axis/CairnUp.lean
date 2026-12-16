import KiteDiamond
import BightChart

/-!
# At least one fixed rotated diagonal has a complete record ladder

The rotation is chosen only once, independently of the threshold.
The axis invariant fixes exactly one parity giving east arrivals
on that side. This part applies to arbitrary, even infinite boards.
-/
namespace LangtonsAnt.Pigment.Cairn
open Palette
set_option maxHeartbeats 820000
variable {s : State} {r : Direction} {H : Int} {t : Nat} {o : Point}

def Unbounded (s : State) (r : Direction) :=
  ∀ H : Int, ∃ t, H≤Bight.level r (run s t).pos

theorem unbounded (s : State) : ∃ r, Unbounded s r := by
  apply Classical.byContradiction
  intro q
  have u (r : Direction) : ∃ h : Int, ∀ i, Bight.level r (run s i).pos<h := by
    apply Classical.byContradiction
    intro w
    apply q
    refine ⟨r,?_⟩
    intro h
    apply Classical.byContradiction
    intro v
    exact w ⟨h,fun i => Int.lt_of_not_ge (fun b => v ⟨i,b⟩)⟩
  obtain ⟨n,a⟩ := u .north
  obtain ⟨e,b⟩ := u .east
  obtain ⟨w,c⟩ := u .west
  obtain ⟨m,d⟩ := u .south
  obtain ⟨i,l⟩ := Graft.farther s (n.toNat+e.toNat+w.toNat+m.toNat)
  have bound (r : Direction) :
      Bight.level r (run s i).pos<((n.toNat+e.toNat+w.toNat+m.toNat:Nat):Int) := by
    cases r
    · have y := a i;omega
    · have y := b i;omega
    · have y := d i;omega
    have y := c i;omega
  obtain ⟨r,h⟩ := Kite.quadrant (run s i).pos
  have y := bound (inverseRotation r)
  have v : inverseRotation (inverseRotation r)=r := by cases r <;> rfl
  rw [Bight.level,v,h] at y
  have u := (Kite.compare (run s i).pos).1
  omega

def chart (s : State) (r : Direction) := rotateState (inverseRotation r) s

theorem chart_pos (s : State) (r : Direction) (t : Nat) :
    weight (run (chart s r) t).pos=Bight.level r (run s t).pos := by
  rw [chart,rotate_run];rfl

def bit (s : State) (r : Direction) := 1-axisParity (chart s r)
def height (s : State) (r : Direction) (n : Nat) := 2*(n:Int)+bit s r

theorem phase (s : State) (r : Direction) : bit s r=0 ∨ bit s r=1 := by
  unfold bit axisParity;omega

theorem horizontal (s : State) (r : Direction) (n : Nat) :
    (height s r n+1)%2=axisParity (chart s r) := by
  unfold height bit axisParity
  omega

#print axioms unbounded
#print axioms phase
#print axioms horizontal
end LangtonsAnt.Pigment.Cairn
