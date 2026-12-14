import TwinFace

/-! # A two-cut lookahead with paired mass for all remaining cuts -/
namespace LangtonsAnt.RankPorts.TwinWall
open Peek

/-- Remaining mass between endpoints d and n, saturating at zero. -/
def gap (d n : Nat) := 2*(n-d) + d%2 + n%2 - 2

def reserve (d n : Nat) (x : Shape) :=
  if n ≤ d then 0 else
    let one := first (odd d) x + gap (d+1) n
    if n = d+1 then one else max one (pair (odd d) x + gap (d+2) n)

namespace Word
variable (w : Word)

def beyond (f s : Bool) (d : Nat) := shape (ports false (w.view f s d))

theorem beyond_total (f s : Bool) (d : Nat) : total (w.beyond f s d) = w.cross s d :=
  w.view_flow f s d true

theorem beyond_valid (f s : Bool) (d : Nat) : valid (w.beyond f s d) := by
  change flow (ports false (w.view f s d)) true = flow (ports false (w.view f s d)) false
  rw [w.view_flow, w.view_flow]

theorem beyond_match (ht : w.Trimmed) (f s : Bool) (d : Nat) (hs : s = w.side) (hd : d < w.depth) :
    compatible (odd d) (shape (w.face f s d)) (w.beyond f s d) = true := by
  rw [w.face_eq]
  exact compatible_ok (w.view_legal ht f s d hs hd)

theorem beyond_shape (f s : Bool) (d : Nat) :
    shape (w.face f s (d+1)) = shift (odd d) (w.beyond f s d) := by
  rw [w.face_shape f s d, WideBand.shape_send, shape_shift]
  rfl

theorem gap_ok (s : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.mass s d + gap d n ≤ w.mass s n := by
  have := w.mass_gap_sharp s hd hn
  have := w.mass_gap s hd hn
  unfold gap
  omega

theorem reserve_ok (ht : w.Trimmed) (f s : Bool) (d n : Nat)
    (hs : s = w.side) (hd : d ≤ n) (hn : n ≤ w.depth) :
    w.mass s d + TwinWall.reserve d n (shape (w.face f s d)) ≤ w.mass s n := by
  have hw := w.depth_le
  have hgap := w.gap_ok s hd (by omega : n ≤ w.span)
  rw [TwinWall.reserve]
  split
  next => omega
  next =>
    have hy : 0 < total (w.beyond f s d) := by
      rw [w.beyond_total]; exact w.cross_pos s (by omega)
    have h := w.beyond_match ht f s d hs (by omega)
    have h₁ := (first_ok h (w.face_valid f s d) (w.beyond_valid f s d) hy).1
    rw [w.beyond_total] at h₁
    have h₂ := w.gap_ok s (d:=d+1) (n:=n) (by omega) (by omega)
    rw [w.mass_step] at h₂
    dsimp only
    split
    next => omega
    next =>
      have hz : 0 < total (w.beyond f s (d+1)) := by
        rw [w.beyond_total]; exact w.cross_pos s (by omega)
      have h' := w.beyond_match ht f s (d+1) hs (by omega)
      have he : odd (d+1) = !(odd d) := by
        by_cases h : d%2=1
        · simp [odd, h, show (d+1)%2 ≠ 1 by omega]
        · simp [odd, h, show (d+1)%2 = 1 by omega]
      rw [he,w.beyond_shape] at h'
      have h₃ := pair_ok (w.face_valid f s d) (w.beyond_valid f s d)
        (w.beyond_valid f s (d+1)) hy hz h h'
      rw [w.beyond_total,w.beyond_total] at h₃
      have h₄ := w.gap_ok s (d:=d+1+1) (n:=n) (by omega) (by omega)
      rw [w.mass_step,w.mass_step] at h₄
      rw [show d+1+1 = d+2 from rfl] at h₄
      rw [Nat.max_def]
      split <;> omega

end Word
end LangtonsAnt.RankPorts.TwinWall
