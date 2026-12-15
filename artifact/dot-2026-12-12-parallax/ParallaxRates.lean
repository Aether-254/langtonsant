import ParallaxClean

/-!
# The cost of a potentially ambiguous phase

For radius four the critical count is 17; for radius five it is
15; from six onward it is 14. In every phase one of two things
happens: the cost meets the relevant threshold, or the origin is
queried again within 92 steps.
-/
namespace LangtonsAnt.Pigment.Parallax
open Dial Seal Fuse Meter SpanRay Compass
set_option maxHeartbeats 0
variable {f : FiniteState} {R n C : Nat} {i : Fin 104}

def critical (R : Nat) := if R≤4 then 17 else if R=5 then 15 else 14

def possible (R C : Nat) : Prop := R≤3 ∨ C<critical R

def delay : Nat → Nat
  | 1 | 2 | 7 | 8 | 11 | 12 | 19 | 20 | 29 | 82 | 83 | 91 | 92 | 97 => 4
  | 6 | 9 | 18 | 80 | 81 | 89 => 8
  | 28 | 88 | 93 => 12
  | 79 => 20
  | 85 | 86 => 28
  | 17 => 40
  | 27 => 56
  | 15 | 16 => 64
  | 10 | 13 => 68
  | 14 | 84 => 76
  | 87 => 92
  | _ => 0

def Account : Prop :=
  ∀ i : Fin 104, critical (Pocket.capacity i)≤Compass.price i ∨
    (0<delay i.val ∧ delay i.val≤92 ∧ (puppet (i.val+delay i.val)).1=point i)

def Examples : Prop :=
  Last 0 ∧ Pocket.capacity 0≤5 ∧ Compass.price 0=15 ∧
  Last 78 ∧ Pocket.capacity 78≤6 ∧ Compass.price 78=14

theorem antitone {r : Nat} (l : r≤R) : critical R≤critical r := by
  unfold critical
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem enough (l : 3≤R) : 131≤Pocket.budget R := by
  by_cases a : R≤6
  · exact Pocket.positive (Pocket.small.mpr ⟨l,a⟩)
  rw [Pocket.large (by omega)]
  have z := SpanRay.generous (show 7≤R by omega)
  omega

theorem charge_upper (h : Signal f.toState i) :
    Compass.price i≤f.black.length+1 := by
  have e := h.lower
  have l : (rest i).length≤(mask i).length := List.length_erase_le
  unfold Compass.price
  omega

theorem charge_black (h : Signal f.toState i) (ink : readColor f.toState 0=true) :
    Compass.price i≤f.black.length := by
  have g := bare_signal i 0
  rw [←h,ink] at g
  have m : point i∈mask i := of_decide_eq_true g
  have l := h.lower
  have d := List.length_pos_of_mem m
  unfold Compass.price rest
  rw [List.length_erase_of_mem m]
  omega

theorem charge (acc : Account) (l : Pocket.budget R≤n) (box : Bounded f.toState R)
    (h : Signal f.toState i) (a : ¬Back f.toState n) : critical R≤Compass.price i := by
  have m := (Pocket.fits_iff Pocket.capacities).mp (Pocket.necessary box h)
  obtain z|⟨u,v,w⟩ := acc i
  · exact Nat.le_trans (antitone m) z
  obtain ⟨r,q,b,e⟩ := SpanRay.normalize f.toState i
  have x := h.change r q
  rw [e] at x
  have k := enough (Pocket.minimum Pocket.capacities box ⟨i,h⟩)
  exfalso
  apply a
  refine ⟨_,u,by omega,undo (r:=r) (v:=q) ?_⟩
  rw [e,placed_at x,w]
  rfl

#print axioms antitone
#print axioms enough
#print axioms charge_upper
#print axioms charge_black
#print axioms charge
end LangtonsAnt.Pigment.Parallax
