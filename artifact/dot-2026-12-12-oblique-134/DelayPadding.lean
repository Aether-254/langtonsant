import DelayCross

/-!
# One retimed model for all shorter periods

Choose a seam on the opposite wall. On layer t insert H-P units
at each lift of the seam. This is monotone on normalized clocks;
on every scanned edge it changes the whole-period lag from P to H
without disturbing the unit step. The intervening three layers
ensure that neither endpoint of such an edge can be at the seam.
-/
namespace LangtonsAnt.RankPorts.Delay

structure Padded {w : Word} (v : Window w) (s : Bool) (H : Nat) where
  large : w.P ≤ H
  cap : H ≤ 138
  cut : Nat
  live : cut < w.P
  far : v.height s cut = (v.span : Int)

theorem Window.seam {w : Word} (v : Window w) (s : Bool) {H : Nat}
    (hl : w.P ≤ H) (hc : H ≤ 138) : Nonempty (Padded v s H) := by
  cases s
  · obtain ⟨i,hi,he⟩ := v.upper
    exact ⟨⟨hl,hc,i,hi,by simp [Window.height, he, v.span_cast]⟩⟩
  · obtain ⟨i,hi,he⟩ := v.lower
    exact ⟨⟨hl,hc,i,hi,by simp [Window.height, he, v.span_cast]⟩⟩

def swing (k h : Bool) : Int := if k == h then 1 else -1
def rise (s k : Bool) : Int := if k then 0 else -sign s

def shift (P : Nat) (s k h : Bool) :=
  if k then shortLag s h else longLag P s h

theorem shift_eq (P : Nat) (s k h : Bool) :
    shift P s k h = swing k h + (P : Int) * rise s k + 4 * dist s k := by
  cases s <;> cases k <;> cases h <;>
    simp [shift,shortLag,longLag,swing,rise,dist,sign] <;> omega

private theorem phase_div {d m : Int} (hm : 0 < m) (hl : -m ≤ d) (hu : d < m) :
    d/m = if d < 0 then -1 else 0 := by
  split
  next hd =>
    have h := Int.ediv_eq_zero_of_lt (show 0 ≤ d+m by omega) (show d+m < m by omega)
    rw [show d+m = d+m*1 by omega, Int.add_mul_ediv_left _ _ (by omega)] at h
    omega
  next hd => exact Int.ediv_eq_zero_of_lt (by omega) hu

namespace Padded
variable {w : Word} {v : Window w} {s : Bool} {H : Nat} (u : Padded v s H)

def pad (t x : Int) : Int :=
  x + ((H : Int)-w.P) * ((x + 4*t - u.cut) / w.P)

theorem mono (t : Int) {x y : Int} (h : x+4 ≤ y) :
    u.pad t x + 4 ≤ u.pad t y := by
  have h₀ := u.large
  have h₁ := w.pos
  have h₃ := Int.ediv_le_ediv (show 0 < (w.P : Int) by omega)
    (show x+4*t-u.cut ≤ y+4*t-u.cut by omega)
  have h₄ := Int.mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (H : Int)-w.P by omega)
  unfold pad
  omega

theorem pad_eq (i : Nat) :
    u.pad (w.label i) (w.clock i) =
      (i : Int) + (H : Int) * alt w.q (wordPos w.read i) - 4*w.label i +
        ((H : Int)-w.P) * (((i : Int)-u.cut)/w.P) := by
  have hp := w.pos
  have he : w.clock i + 4*w.label i - u.cut =
      (i : Int) - u.cut + w.P * alt w.q (wordPos w.read i) := by unfold Word.clock; omega
  rw [pad, he, Int.add_mul_ediv_left _ _ (by omega), Int.mul_add,
    Int.sub_mul (H : Int) w.P (alt w.q _), Word.clock]
  omega

theorem small {i : Nat} (hi : i < w.P) :
    Small (u.pad (w.label i) (w.clock i)) := by
  have hq := u.live
  have hp := u.large
  have hc := u.cap
  have hx := wordPos_bounds w.read i
  have hy := w.altitude hi
  have hl := Int.mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ (H : Int) by omega)
  have hu := Int.mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ (H : Int) by omega)
  rw [pad_eq, phase_div (by omega) (by omega) (by omega)]
  unfold Small Word.label tilt
  split <;> simp <;> omega

theorem avoid {d i : Nat} (h : d+3 < v.span) (_hi : i < w.P)
    (ht : w.label i = v.layerAt s d) :
    i ≠ u.cut ∧ i+1 ≠ u.cut ∧ (i+1 ≠ w.P ∨ u.cut ≠ 0) := by
  have hx := (v.height_eq s d i).mpr ht
  have hf := u.far
  have hh : v.height s (i+1) ≤ (d : Int)+3 := by
    rw [v.height_step,hx]
    unfold stride
    split <;> split <;> omega
  refine ⟨?_,?_,?_⟩
  · intro e; rw [e] at hx; omega
  · intro e; rw [e] at hh; omega
  · by_cases he : i+1 = w.P
    · right; intro hz; rw [he,v.height_end,← hz] at hh; omega
    · exact .inl he

theorem seam_free {d i : Nat} (h : d+3 < v.span) (hi : i < w.P)
    (ht : w.label i = v.layerAt s d) (b : Int) (hb : -1 ≤ b ∧ b ≤ 1) :
    (((i : Int) + b - u.cut) / w.P) = (((i : Int) - u.cut) / w.P) := by
  have hh := u.avoid h hi ht
  have hu := u.live
  rw [phase_div (by omega) (by omega) (by omega),
    phase_div (by omega) (by omega) (by omega)]
  split <;> split <;> omega

theorem moved {d i : Nat} (h : d+3 < v.span) (hi : i < w.P)
    (ht : w.label i = v.layerAt s d) (k a : Bool) :
    u.pad (near s (w.label i) k) (w.clock i + shift w.P s k a) =
      u.pad (w.label i) (w.clock i) + shift H s k a := by
  have hp := w.pos
  have hh := u.seam_free h hi ht (swing k a) (by unfold swing; split <;> omega)
  have he : w.clock i + shift w.P s k a + 4*near s (w.label i) k - u.cut =
      (i : Int) + swing k a - u.cut + w.P * (alt w.q (wordPos w.read i) + rise s k) := by
    rw [shift_eq,near,Word.clock,Int.mul_add]
    omega
  rw [pad_eq,pad,he,Int.add_mul_ediv_left _ _ (by omega),hh,
    shift_eq,shift_eq,Word.clock,Int.mul_add,Int.mul_add,
    Int.sub_mul (H : Int) w.P (alt w.q _),Int.sub_mul (H : Int) w.P (rise s k)]
  omega

end Padded
end LangtonsAnt.RankPorts.Delay
