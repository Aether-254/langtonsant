import RankedRelabel

namespace LangtonsAnt.RankPorts.ShortWord
open Peek
variable (w : ShortWord)

def beyond (f s : Bool) (d : Nat) := shape (ports false (w.view f s d))

theorem beyond_total (f s : Bool) (d : Nat) : total (w.beyond f s d) = w.cross s d :=
  w.view_flow f s d true

theorem beyond_valid (f s : Bool) (d : Nat) : valid (w.beyond f s d) := by
  change flow (ports false (w.view f s d)) true = flow (ports false (w.view f s d)) false
  rw [w.view_flow, w.view_flow]

theorem beyond_match (f s : Bool) (d : Nat) :
    compatible (odd d) (shape (w.face f s d)) (w.beyond f s d) = true := by
  rw [w.face_eq]
  exact compatible_ok (w.view_legal f s d)

theorem beyond_shape (f s : Bool) (d : Nat) (hw : 14 ≤ w.span) (hk : w.CutAway s) (hd : d < 13) :
    shape (w.face f s (d+1)) = shift (odd d) (w.beyond f s d) := by
  rw [w.face_step f s d hw hk hd, Band.shape_send, shape_shift]
  rfl

theorem need (f s : Bool) (d : Nat) (hw : 14 ≤ w.span) (hk : w.CutAway s)
    (hd : d ≤ 7) :
    w.mass s d + reserve (7-d) (odd d) (shape (w.face f s d)) ≤ w.mass s 7 := by
  have hy : 0 < total (w.beyond f s d) := by
    rw [w.beyond_total]; exact w.cross_pos s (by omega)
  have h := w.beyond_match f s d
  have h₁ := (first_ok h (w.face_valid f s d) (w.beyond_valid f s d) hy).1
  rw [w.beyond_total] at h₁
  rw [reserve]
  split
  next =>
    rw [show d = 7 by omega]
    omega
  next =>
    split
    next =>
      rw [show 7 = d+1 by omega, w.mass_step]
      omega
    next =>
      have hz : 0 < total (w.beyond f s (d+1)) := by
        rw [w.beyond_total]; exact w.cross_pos s (by omega)
      have h' := w.beyond_match f s (d+1)
      have he : odd (d+1) = !(odd d) := by
        by_cases h : d%2=1
        · simp [odd, h, show (d+1)%2 ≠ 1 by omega]
        · simp [odd, h, show (d+1)%2 = 1 by omega]
      rw [he, w.beyond_shape f s d hw hk (by omega)] at h'
      have h₂ := pair_ok (w.face_valid f s d) (w.beyond_valid f s d)
        (w.beyond_valid f s (d+1)) hy hz h h'
      rw [w.beyond_total, w.beyond_total] at h₂
      have h₃ := w.mass_gap s (d := d+1+1) (n := 7) (by omega) (by omega)
      rw [w.mass_step, w.mass_step] at h₃
      omega

end LangtonsAnt.RankPorts.ShortWord
