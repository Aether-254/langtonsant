import GulfFaces

/-!
# Excluding an opposite row of size eight

If the two transits are not aligned and both of their predecessors
are facing the seam, there are two types of incident shape: they use
the same rail or the other admissible difference. In the second case
the minimum opposite face has total six; equality fixes all its ports.
-/
namespace LangtonsAnt.RankPorts.Gulf
open Peek (laneMin lane_ok)
open Triad (Shape)

def coupled : Triad.Shape := ⟨3,0,0,3,0,0⟩
def separate (s : Bool) : Triad.Shape :=
  if s then ⟨1,2,0,2,1,0⟩ else ⟨1,0,2,2,0,1⟩
def least (s : Bool) : Triad.Shape :=
  if s then ⟨1,2,3,3,2,1⟩ else ⟨1,3,2,3,1,2⟩

private theorem small {i o a b : Nat} {p : Bool} (h : laneOK p i o a b=true) :
    i+a=o+b ∧ laneMin p i o ≤ a+b ∧ i+o ≤ 3*(a+b)+2 := by
  have hw := lane_ok h
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  omega

theorem thin {x y : Triad.Shape} {p : Bool} (h : Triad.compatible p x y=true)
    (hx : Triad.valid x) (hy : Triad.valid y) :
    Triad.total x ≤ 3 * Triad.total y + 3 := by
  simp only [Triad.compatible,Bool.and_eq_true] at h
  have hi := (small h.1.1).2.2
  have hj := (small h.1.2).2.2
  have hk := (small h.2).2.2
  unfold Triad.valid at hx hy
  unfold Triad.total
  omega

private theorem force {s : Bool} {x b : Triad.Shape}
    (hx : x=coupled ∨ x=separate s)
    (h : Triad.compatible true (Triad.shiftShape (!s) false x) b=true)
    (hb : Triad.valid b) :
    7 ≤ Triad.total b ∨ b=least s := by
  simp only [Triad.compatible,Bool.and_eq_true] at h
  obtain ⟨ei,li,_⟩ := small h.1.1
  obtain ⟨ej,lj,_⟩ := small h.1.2
  obtain ⟨ek,lk,_⟩ := small h.2
  cases b with
  | mk i j k u v z =>
    rcases hx with rfl|rfl <;> cases s <;>
      simp [coupled,separate,least,Triad.shiftShape,Triad.valid,Triad.total,
        laneMin,Peek.bit] at ei ej ek li lj lk hb ⊢ <;> omega

private theorem narrow {s : Bool} {c : Triad.Shape}
    (h : Triad.compatible false (Triad.shiftShape (!s) true (least s)) c=true)
    (hc : Triad.valid c) : Triad.total c ≠ 2 := by
  intro h₂
  cases s <;>
    simp [Triad.compatible,Triad.shiftShape,least,laneOK,Triad.valid,Triad.total] at h hc h₂ <;>
    omega

theorem hard {s : Bool} {x b c : Triad.Shape} (hx : x=coupled ∨ x=separate s)
    (h : Triad.compatible true (Triad.shiftShape (!s) false x) b=true)
    (hb : Triad.valid b)
    (hh : Triad.compatible false (Triad.shiftShape (!s) true b) c=true)
    (hc : Triad.valid c) :
    6 ≤ Triad.total b ∧ Triad.total b + Triad.total c ≠ 8 := by
  rcases force hx h hb with h₇|rfl
  · have ht := thin hh (Triad.shift_valid _ _ _ hb) hc
    rw [Triad.shift_total _ _ _ hb] at ht
    omega
  · have ht := narrow hh hc
    rw [show Triad.total (least s)=6 by cases s <;> rfl]
    omega

end LangtonsAnt.RankPorts.Gulf
