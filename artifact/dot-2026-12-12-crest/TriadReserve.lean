import TriadShape

/-!
# A two-step lower bound specific to three ordered lanes

Each lane sees two different lanes at the next interface. Consequently
the total of two successive cuts covers the incidences issued by any
single lane. The pace term uses three, not two, separate rounding errors.
-/
namespace LangtonsAnt.RankPorts.Triad
open Peek (laneMin bit lane_ok)

def pace (p : Bool) (j : Nat) := max 1 ((j + 3*bit p - 1)/3)

def first (p : Bool) (x : Shape) :=
  max 1 ((laneMin p x.i x.u + laneMin p x.j x.v + laneMin p x.k x.z + 1)/2)

def pair (p : Bool) (x : Shape) :=
  max (max (max (laneMin p x.i x.u) (laneMin p x.j x.v)) (laneMin p x.k x.z))
    (first p x + pace (!p) (first p x))

def reserve (n : Nat) (p : Bool) (x : Shape) :=
  if n = 0 then 0 else if n = 1 then first p x else pair p x + (n-2)

theorem first_ok {p : Bool} {x y : Shape} (h : compatible p x y = true)
    (hx : valid x) (hy : valid y) (hj : 0 < total y) :
    first p x ≤ total y ∧ pace p (total x) ≤ total y := by
  simp only [compatible,Bool.and_eq_true] at h
  have h₁ := lane_ok h.1.1
  have h₂ := lane_ok h.1.2
  have h₃ := lane_ok h.2
  unfold valid at hx hy
  unfold total at hj
  unfold first pace total
  omega

private theorem two_incidence {s p : Bool} {y z : Shape}
    (hy : valid y) (hz : valid z) (h : compatible (!p) (shiftShape s p y) z = true) :
    y.i + y.u ≤ total y + total z ∧ y.j + y.v ≤ total y + total z ∧
      y.k + y.z ≤ total y + total z := by
  simp only [compatible,Bool.and_eq_true] at h
  have h₁ := (lane_ok h.1.1).2
  have h₂ := (lane_ok h.1.2).2
  have h₃ := (lane_ok h.2).2
  unfold valid at hy hz
  unfold total
  cases s <;> cases p <;>
    simp only [shiftShape, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h₃ <;> omega

theorem pair_ok {s p : Bool} {x y z : Shape}
    (hx : valid x) (hy : valid y) (hz : valid z)
    (hj : 0 < total y) (hk : 0 < total z)
    (h : compatible p x y = true) (h' : compatible (!p) (shiftShape s p y) z = true) :
    pair p x ≤ total y + total z := by
  have h₁ := (first_ok h hx hy hj).1
  have h₂ := (first_ok h' (shift_valid s p y hy) hz hk).2
  rw [shift_total s p y hy] at h₂
  have h₃ := two_incidence hy hz h'
  simp only [compatible,Bool.and_eq_true] at h
  have hl := (lane_ok h.1.1).1
  have hm := (lane_ok h.1.2).1
  have hr := (lane_ok h.2).1
  unfold pace at h₂
  unfold pair pace
  omega

namespace Word
variable (w : Word)

theorem face_valid (s : Bool) (d : Nat) : valid (shape (w.front s d)) := w.front_equal s d

def beyond (s : Bool) (d : Nat) := shape (ports false (w.strip s d))

theorem beyond_total (s : Bool) (d : Nat) : total (w.beyond s d) = w.cross s d :=
  w.far_flow s d true

theorem beyond_valid (s : Bool) (d : Nat) : valid (w.beyond s d) := by
  change flow (ports false (w.strip s d)) true = flow (ports false (w.strip s d)) false
  rw [w.far_flow, w.far_flow]

theorem beyond_match (s : Bool) (d : Nat) :
    compatible (odd d) (shape (w.front s d)) (w.beyond s d) = true := by
  exact compatible_ok (w.strip_legal s d)

theorem beyond_shape (s : Bool) (d : Nat) (hw : 14 ≤ w.span) (hk : w.CutAway s) (hd : d < 13) :
    shape (w.front s (d+1)) = shiftShape s (odd d) (w.beyond s d) := by
  rw [w.front_step s d hw hk hd, shape_send]
  rfl

theorem need (s : Bool) (d n : Nat) (hw : 14 ≤ w.span) (hk : w.CutAway s)
    (hd : d ≤ n) (hn : n ≤ 13) :
    w.mass s d + reserve (n-d) (odd d) (shape (w.front s d)) ≤ w.mass s n := by
  have hy : 0 < total (w.beyond s d) := by
    rw [w.beyond_total]; exact w.cross_pos s (by omega)
  have h := w.beyond_match s d
  have h₁ := (first_ok h (w.face_valid s d) (w.beyond_valid s d) hy).1
  rw [w.beyond_total] at h₁
  rw [reserve]
  split
  next =>
    rw [show d = n by omega]
    omega
  next =>
    split
    next =>
      rw [show n = d+1 by omega, w.mass_step]
      omega
    next =>
      have hz : 0 < total (w.beyond s (d+1)) := by
        rw [w.beyond_total]; exact w.cross_pos s (by omega)
      have h' := w.beyond_match s (d+1)
      have he : odd (d+1) = !(odd d) := by
        by_cases h : d%2=1
        · simp [odd, h, show (d+1)%2 ≠ 1 by omega]
        · simp [odd, h, show (d+1)%2 = 1 by omega]
      rw [he, w.beyond_shape s d hw hk (by omega)] at h'
      have h₂ := pair_ok (w.face_valid s d) (w.beyond_valid s d)
        (w.beyond_valid s (d+1)) hy hz h h'
      rw [w.beyond_total, w.beyond_total] at h₂
      have h₃ := w.mass_gap s (d := d+1+1) (n := n) (by omega) (by omega)
      rw [w.mass_step, w.mass_step] at h₃
      omega

end Word
end LangtonsAnt.RankPorts.Triad
