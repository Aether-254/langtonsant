import TackCofinal
import CairnShift

/-!
# The one-period debt test under eventual position translation

Given a verified lap above the CAIRN transport cutoff, translate it
cofinally, keeping the same debt. Two consecutive copies eliminate
the one-unit endpoint correction. No existence of a lag is assumed
except in the hypotheses; shifts concern positions only.
-/
namespace LangtonsAnt.Pigment.Tack
open Palette
open Cairn (Shift cutoff level_add)
set_option maxHeartbeats 845000
variable {s : State} {f : FiniteState} {r : Direction} {o p v : Point}
  {t u d T P : Nat}

theorem same_debt (r : Direction) (o p v : Point) :
    debt r (addPoint o v) (addPoint p v)=debt r o p := by
  unfold debt
  rw [(shifted ..).2,(shifted ..).2]
  omega

theorem Train.transport (a : Train s r t o u p d) (h : Shift s T P v)
    (g : 0<Bight.level r v) (b : (cutoff s T P:Int)<Bight.level r o) :
    Train s r (t+P) (addPoint o v) (u+P) (addPoint p v) d := by
  induction a with
  | start z => exact .start (h.record g b z)
  | @step j p u q k prev z w ih =>
    have low := prev.ends.2.2
    have y := h.record g (by omega) z
    have x : Bight.level r (addPoint q v)=Bight.level r (addPoint p v)+2 := by
      rw [level_add,level_add,w];omega
    simpa only [same_debt] using ih.step y x

def Lap (s : State) (r : Direction) (t : Nat) (o : Point) (P : Nat) (v : Point) (d : Nat) :=
  Train s r t o (t+P) (addPoint o v) d

theorem Lap.higher (a : Lap s r t o P v d) (h : Shift s T P v)
    (g : 0<Bight.level r v) (b : (cutoff s T P:Int)<Bight.level r o) (k : Nat) :
    ∃ j p, Bight.level r o+k≤Bight.level r p ∧ Lap s r j p P v d := by
  induction k with
  | zero => exact ⟨t,o,by omega,a⟩
  | succ k ih =>
    obtain ⟨j,p,l,x⟩ := ih
    exact ⟨j+P,addPoint p v,by rw [level_add];omega,
      Train.transport x h g (by omega)⟩

theorem Lap.cheap (a : Lap s r t o P v d) (h : Shift s T P v)
    (g : 0<Bight.level r v) (b : (cutoff s T P:Int)<Bight.level r o)
    (c : 4*(d:Int)<X r v) : Frequent s := by
  intro K
  obtain ⟨j,p,l,x⟩ := a.higher h g b ((K:Int)-Bight.level r o+1).toNat
  have y := Train.transport x h g (by omega)
  have z := Train.append x y
  refine ⟨r,j,p,j+P+P,addPoint (addPoint p v) v,d+d,by omega,z,?_⟩
  rw [(shifted ..).1,(shifted ..).1]
  omega

theorem Lap.direct (a : Lap f.toState r t o P v d) (h : Shift f.toState T P v)
    (g : 0<Bight.level r v) (b : (cutoff f.toState T P:Int)<Bight.level r o)
    (c : 4*(d:Int)<X r v) : Quay.Direct f 2 :=
  (a.cheap h g b c).direct

#print axioms same_debt
#print axioms Train.transport
#print axioms Lap.higher
#print axioms Lap.cheap
#print axioms Lap.direct
end LangtonsAnt.Pigment.Tack
