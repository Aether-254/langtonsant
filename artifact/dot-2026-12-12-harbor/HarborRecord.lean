import HarborFlight

/-!
# A finite replacement for the SILL pivot test

Only two sites on the original top auxiliary row are restricted.
All other older sites on that line may have arbitrary histories.
-/
namespace LangtonsAnt.Pigment.Harbor
open Palette
open Ledger (Match)
open Bight (view)
open Buoy (place)
open Inlet (Record)
open Sill (On pivot pivot_height stamped)
set_option maxHeartbeats 830000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

def Free (s : State) (t : Nat) (r : Direction) (o : Point) :=
  (¬∃ i, i+2<t ∧ (run s i).pos=place r o (0,-2)) ∧
  (¬∃ i, i+2<t ∧ (run s i).pos=place r o (-3,1))

def edited (f : FiniteState) (r : Direction) (o : Point) :=
  add f r (pivot r o)

theorem original (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Clear f (t-2) r (pivot r o) ↔ Free f.toState t r o := by
  exact and_congr (Bool.eq_false_iff.trans (not_congr (stamped z b 1)))
    (Bool.eq_false_iff.trans (not_congr (stamped z b (-2))))

theorem Probe.record (a : Probe) (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Echo (edited f r o) (t-2) r (pivot r o) ↔ Free f.toState t r o :=
  (a.exact (Sill.prior z b) (by rw [pivot_height];omega)).trans (original z b)

theorem Probe.test (a : Probe) (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Fuse.Same (view r (pivot r o) (edited f r o).toState (t-2)) starter.toState 93 ↔
      Free f.toState t r o :=
  (a.window (Sill.prior z b) (by rw [pivot_height];omega)).trans (original z b)

theorem offset (r : Direction) (o : Point) :
    place r (pivot r o) (1,0)=place r o (0,-1) ∧
    place r (pivot r o) (2,4)=place r o (1,3) := by
  cases r <;> constructor <;> apply Prod.ext <;>
    simp only [place,pivot,addPoint,rotatePoint] <;> omega

theorem Probe.flight (a : Probe) (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) (u : Free f.toState t r o) :
    Match f (edited f r o) (t+1) ∧
    readColor f.toState (t+1)=false ∧ readColor (edited f r o).toState (t+1)=true ∧
    First (edited f r o) (t+1) (place r o (0,-1)) ∧
    First (edited f r o) (t+34) (place r o (1,3)) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom (edited f r o).toState (t+991) 104 v ∧
      StandardHighwayFrom (edited f r o).toState (t+1093) v := by
  have k := (z.arrival b).late
  have e := (a.record z b).mpr u
  have h := Sill.prior z b
  have m := a.preserved h e
  have y := a.changed h e (by rw [pivot_height];omega)
  have p := a.contacts h e
  have v := a.clock e
  rw [show t-2+3=t+1 by omega] at m y p
  rw [show t-2+36=t+34 by omega,(offset ..).1,(offset ..).2] at p
  rw [show t-2+993=t+991 by omega,show t-2+1095=t+1093 by omega] at v
  exact ⟨m,y.1,y.2,p.1,p.2,v⟩

theorem Probe.install (a : Probe) (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) (u : Free f.toState t r o)
    (n : N≤t+1) (v : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (edited f r o) N R 2 :=
  a.extension (Sill.prior z b) ((a.record z b).mpr u)
    (by rw [pivot_height];omega) (by omega) (by rw [pivot_height];omega)

theorem relax (h : Sill.Vacant s t r o) : Free s t r o :=
  ⟨fun ⟨i,l,x⟩ => h 1 (.inr (.inr rfl)) i l x,
   fun ⟨i,l,x⟩ => h (-2) (.inr (.inl rfl)) i l x⟩

#print axioms original
#print axioms Probe.record
#print axioms Probe.test
#print axioms offset
#print axioms Probe.flight
#print axioms Probe.install
#print axioms relax
end LangtonsAnt.Pigment.Harbor
