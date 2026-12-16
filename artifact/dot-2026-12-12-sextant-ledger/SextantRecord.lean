import SextantPath
import SluiceLink

/-!
# Original-coordinate checksum and executable single-count repair

At an INLET record q counts all earlier visits on row −3; a
counts visits strictly before t−2 on row −2. End colors are taken
just before the record read. All indices are local to its chart.
-/
namespace LangtonsAnt.Pigment.Sextant
open Palette Sluice
open Inlet (Record)
open Buoy (place)
set_option maxHeartbeats 820000
variable {s : State} {f : FiniteState} {n t : Nat} {r : Direction} {o : Point}

def earlier (s : State) (t : Nat) (r : Direction) (o : Point) (i : Int) :=
  count s (place r o (A i)) (t-2)

theorem local_upper (s : State) (n : Nat) (r : Direction) (o : Point) :
    earlier s (n+3) r o=upperHits (normalize r o s) n := by
  funext i
  exact Sluice.convert r o s (A i) (n+1)

theorem record (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    Chart (profile f.toState t r o) (earlier f.toState t r o) t := by
  obtain ⟨n,rfl,e⟩ := fresh z b
  rw [local_upper,normalized]
  exact calibrated e

theorem repair (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o)
    (i : Int) :
    read (erase (profile f.toState t r o) i) t i ((run f.toState t).board (place r o (Q i)))=
      profile f.toState t r o i := by
  apply (record z b).correct
  obtain ⟨n,rfl,e⟩ := fresh z b
  rw [normalized,←Bight.view_bit,Bight.view,←normalize_run]
  exact parity e i

theorem record_right (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    profile f.toState t r o 2=3 ↔ scan (half (profile f.toState t r o)) 3 (t-2)%2=0 :=
  (record z b).halves.2.2

#print axioms local_upper
#print axioms record
#print axioms repair
#print axioms record_right
end LangtonsAnt.Pigment.Sextant
