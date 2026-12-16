import SillLaunch
import InletCofinal

/-!
# The pivot two updates before the high record

The clear-boundary condition becomes a condition on earlier head
positions alone. Here x labels the local position (x−1,−x−1)
relative to the final record, not relative to the global origin.
-/
namespace LangtonsAnt.Pigment.Sill
open Palette Bight Inlet
open Buoy (place)
set_option maxHeartbeats 830000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {t n : Nat}

def pivot (r : Direction) (o : Point) := place r o (-1,-1)
def cell (x : Int) : Point := (x-1,-x-1)

def Vacant (s : State) (t : Nat) (r : Direction) (o : Point) :=
  ∀ x, Need x → ∀ i, i+2<t → (run s i).pos≠place r o (cell x)

theorem cell_at (r : Direction) (o : Point) (x : Int) :
    place r (pivot r o) (On x)=place r o (cell x) := by
  cases r <;> apply Prod.ext <;>
    simp only [place,pivot,On,cell,addPoint,rotatePoint] <;> omega

theorem pivot_height (r : Direction) (o : Point) :
    Bight.level r (pivot r o)=Bight.level r o-2 := by
  rw [pivot,shifted,show weight (-1,-1)= -2 by rfl]
  omega

theorem origin_at (r : Direction) (o : Point) (s : State) (i : Nat)
    (p : (run s i).pos=o) : (view r o s i).pos=(0,0) := by
  rw [view,←normalize_run]
  exact (Inlet.here ..).mp (p.trans (Inlet.zero r o).symm)

theorem lead (a : Arrival (normalize r o f.toState) (n+3)) :
    Hinge f (n+1) r (pivot r o) := by
  have y := (Inlet.here ..).mpr a.back_two.1
  refine ⟨origin_at _ _ _ _ y,?_,?_,?_⟩
  · have h := a.back_two.2
    rw [normalize_run] at h
    exact h
  · intro i l
    have w := a.one (i:=i) (by omega)
    rw [Inlet.offset r o f.toState i,pivot_height]
    omega
  rw [view_bit,Inlet.zero]
  have v := a.first_pair.1
  unfold readColor at v
  rw [a.back_two.1,normalize_run] at v
  change (view r o f.toState (n+1)).board (-1,-1)=true at v
  rw [view_bit] at v
  exact v

theorem prior (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    Hinge f (t-2) r (pivot r o) := by
  have e := z.arrival b
  obtain ⟨n,q⟩ := Nat.le.dest e.late
  rw [Nat.add_comm] at q
  subst t
  exact lead e

theorem stamped (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o)
    (x : Int) :
    (view r (pivot r o) f.toState (t-2)).board (On x)=true ↔
      ∃ i, i+2<t ∧ (run f.toState i).pos=place r o (cell x) := by
  have e := z.arrival b
  have h := e.late
  have a : weight (cell x)= -2 := by simp only [weight,cell];omega
  have v := e.ink (m:=t-2) (by omega) a
  rw [normalize_run] at v
  change (view r o f.toState (t-2)).board (cell x)=true ↔ _ at v
  rw [view_bit] at v
  rw [view_bit,cell_at,v]
  simp only [Inlet.here,show ∀ i : Nat, i<t-2 ↔ i+2<t from fun i => by omega]

theorem vacant_iff (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    Clear f (t-2) r (pivot r o) ↔ Vacant f.toState t r o := by
  constructor
  · intro u x a i l h
    have w := (stamped z b x).mpr ⟨i,l,h⟩
    rw [u x a] at w
    contradiction
  intro v x a
  apply Bool.eq_false_iff.mpr
  intro w
  obtain ⟨i,l,h⟩ := (stamped z b x).mp w
  exact v x a i l h

theorem receipt (h : Probe) (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Echo (Bight.add f r (pivot r o)) (t-2) r (pivot r o) ↔ Vacant f.toState t r o := by
  have u : 2*(radius f:Int)<Bight.level r (pivot r o) := by rw [pivot_height];omega
  exact ((prior z b).exact u h).trans (vacant_iff z b)

#print axioms cell_at
#print axioms pivot_height
#print axioms lead
#print axioms prior
#print axioms stamped
#print axioms vacant_iff
#print axioms receipt
end LangtonsAnt.Pigment.Sill
