import CairnRecord

/-!
# Transport high first passages through an eventual position shift

The chosen threshold clears the entire pre-onset segment and one
further lag. An earlier putative crossing of the translated level
can then be pulled back through that lag.
-/
namespace LangtonsAnt.Pigment.Cairn
open Palette Inlet
open Buoy (place)
set_option maxHeartbeats 770000
variable {s : State} {T P t i : Nat} {r : Direction} {o v : Point}

def Shift (s : State) (T P : Nat) (v : Point) :=
  ∀ i≥T, (run s (i+P)).pos=addPoint (run s i).pos v

def cutoff (s : State) (T P : Nat) := 2*(norm s.pos+T+P)

theorem level_add (r : Direction) (p q : Point) :
    Bight.level r (addPoint p q)=Bight.level r p+Bight.level r q := by
  unfold Bight.level
  rw [rotatePoint_add,weight_addPoint]

theorem Shift.climb (d : Shift s T P v) (l : T≤i) :
    Bight.level r (run s (i+P)).pos=Bight.level r (run s i).pos+Bight.level r v := by
  rw [d i l,level_add]

theorem Shift.unbounded (d : Shift s T P v) (a : 0<Bight.level r v) : Unbounded s r := by
  have w (k : Nat) :
      ∃ i≥T, Bight.level r (run s T).pos+(k:Int)≤Bight.level r (run s i).pos := by
    induction k with
    | zero => exact ⟨T,by omega,by omega⟩
    | succ k ih =>
      obtain ⟨i,b,h⟩ := ih
      exact ⟨i+P,by omega,by rw [d.climb b];omega⟩
  intro H
  obtain ⟨i,_,q⟩ := w (H-Bight.level r (run s T).pos).toNat
  exact ⟨i,by omega⟩

theorem high (h : (cutoff s T P:Int)<Bight.level r (run s i).pos) : T+P<i := by
  have a := Graft.dist s i
  have q := Bight.bounded r (run s i).pos
  unfold cutoff at h
  omega

theorem commute (r : Direction) (o v p : Point) :
    addPoint (place r o p) v=place r (addPoint o v) p := by
  apply Prod.ext <;> simp only [place,addPoint] <;> omega

theorem Shift.record (d : Shift s T P v) (a : 0<Bight.level r v)
    (b : (cutoff s T P:Int)<Bight.level r o) (z : Record s t r o) :
    Record s (t+P) r (addPoint o v) := by
  have q : T+P<t := high (r:=r) (by rw [z.endAt];exact b)
  refine ⟨by rw [d t (by omega),z.endAt],?_,?_⟩
  · obtain ⟨j,y,k⟩ := z.last
    exact ⟨j+P,by omega,by rw [d j (by omega),k,commute]⟩
  intro i l
  rw [level_add]
  by_cases small : i≤T+P
  · have m : Bight.level r (run s i).pos≤(cutoff s T P:Int) :=
      Int.le_of_not_gt (fun x => Nat.not_lt_of_ge small (high x))
    omega
  obtain ⟨j,e⟩ := Nat.le.dest (by omega : P≤i)
  rw [Nat.add_comm] at e
  subst i
  have h := z.past j (by omega)
  rw [d.climb (by omega)];omega

theorem Shift.high_record (d : Shift s T P v) (a : 0<Bight.level r v) (K : Nat) :
    ∃ t o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Record s (t+P) r (addPoint o v) := by
  obtain ⟨t,o,u,z⟩ := (d.unbounded a).record (norm s.pos+cutoff s T P+K+1) (by omega)
  have w := phase s r
  unfold height at u
  exact ⟨t,o,by omega,z,d.record a (by omega) z⟩

#print axioms level_add
#print axioms Shift.climb
#print axioms Shift.unbounded
#print axioms high
#print axioms Shift.record
#print axioms Shift.high_record
end LangtonsAnt.Pigment.Cairn
