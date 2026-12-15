import FarCross
import DelayPadding

/-!
# Shortening an oblique seam

Retiming from an actual period at most 146 to 134 can delete up to
12 ticks from every turn around the cylinder. A reserve on either
side of the opposite wall guarantees the four-tick spacing even when
the time map does not preserve order on arbitrary clock values.
-/
namespace LangtonsAnt.RankPorts.Far
open Delay (swing rise shift shift_eq near dist up alt tilt stride)

structure Padded {w : Word} (v : Window w) (s : Bool) (H : Nat) where
  base : H = 134
  cap : H ≤ 138
  cut : Nat
  live : cut < w.P
  far : v.height s cut = (v.span : Int)

theorem Window.seam {w : Word} (v : Window w) (s : Bool) {H : Nat}
    (hl : H = 134) (hc : H ≤ 138) : Nonempty (Padded v s H) := by
  cases s
  · obtain ⟨i,hi,he⟩ := v.upper
    exact ⟨⟨hl,hc,i,hi,by simp [Window.height, he, v.span_cast]⟩⟩
  · obtain ⟨i,hi,he⟩ := v.lower
    exact ⟨⟨hl,hc,i,hi,by simp [Window.height, he, v.span_cast]⟩⟩

private theorem phase_div {d m : Int} (hm : 0 < m) (hl : -m ≤ d) (hu : d < m) :
    d/m = if d < 0 then -1 else 0 := by
  split
  next hd =>
    have h := Int.ediv_eq_zero_of_lt (show 0 ≤ d+m by omega) (show d+m < m by omega)
    rw [show d+m = d+m*1 by omega, Int.add_mul_ediv_left _ _ (by omega)] at h
    omega
  next hd => exact Int.ediv_eq_zero_of_lt (by omega) hu

namespace Window
variable {w : Word} (v : Window w)

/-- A horizontal move changes height by one; a vertical move by three.
The endpoint axis corrects the mean rate of two units per tick. -/
theorem speed (s : Bool) {i j : Nat} (hij : i ≤ j) :
    let b := 2*((j : Int)-i) + w.hor i - w.hor j
    v.height s j - v.height s i ≤ b ∧ v.height s i - v.height s j ≤ b := by
  induction j with
  | zero => rw [show i = 0 by omega]; simp
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; simp
    have h := ih (by omega)
    have hx : inDir w.read (j+1) = outDir w.read j := rfl
    have ha : (outDir w.read j).horizontal = !(inDir w.read j).horizontal := by
      unfold outDir
      cases w.read j <;> cases inDir w.read j <;> rfl
    rw [v.height_step]
    unfold Word.hor at h ⊢
    unfold stride
    rw [hx,ha]
    cases hi : (inDir w.read j).horizontal <;>
      simp only [hi,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h ⊢ <;>
      split <;> omega

end Window

namespace Padded
variable {w : Word} {v : Window w} {s : Bool} {H : Nat} (u : Padded v s H)

def pad (t x : Int) : Int :=
  x + ((H : Int)-w.P) * ((x + 4*t - u.cut) / w.P)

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


def phase (i : Nat) : Int := (i : Int)-u.cut - w.P * (((i : Int)-u.cut)/w.P)

def lap (i : Nat) : Int := alt w.q (wordPos w.read i) + (((i : Int)-u.cut)/w.P)

theorem reserve {d i : Nat} (hw : 36 ≤ v.span) (hd : d < 18) (hi : i < w.P)
    (ht : w.label i = v.layerAt s d) : 9 ≤ u.phase i ∧ u.phase i ≤ (w.P : Int) - 9 := by
  have he := (v.height_eq s d i).mpr ht
  have hf := u.far
  have hc := u.live
  have hx := v.height_end s
  have hz (j : Nat) : 0 ≤ w.hor j ∧ w.hor j ≤ 1 := by unfold Word.hor; split <;> omega
  have h₀ := hz 0
  have h₁ := hz i
  have h₂ := hz u.cut
  have h₃ := hz w.P
  rw [phase,phase_div (by omega) (by omega) (by omega)]
  split
  · have h := v.speed s (show i ≤ u.cut by omega)
    have hl := v.speed s (show 0 ≤ i by omega)
    have hr := v.speed s (show u.cut ≤ w.P by omega)
    simp only [Int.mul_neg,Int.mul_one]
    omega
  · have h := v.speed s (show u.cut ≤ i by omega)
    have hl := v.speed s (show 0 ≤ u.cut by omega)
    have hr := v.speed s (show i ≤ w.P by omega)
    simp only [Int.mul_zero]
    omega

theorem clock_lap {i : Nat} {t : Int} (ht : w.label i = t) :
    w.clock i = (u.cut : Int) - 4*t + w.P*u.lap i + u.phase i := by
  rw [Word.clock, ht, lap, phase, Int.mul_add]
  omega

theorem pad_lap {i : Nat} {t : Int} (ht : w.label i = t) :
    u.pad t (w.clock i) = (u.cut : Int) - 4*t + H*u.lap i + u.phase i := by
  rw [← ht, u.pad_eq, lap, phase, Int.mul_add, Int.sub_mul]
  omega

/-- The time map is monotone on the layers actually read by the scanner.
Distinct lifts are separated by at least 18 − (146 − 134) ticks. -/
theorem mono {d i j : Nat} (hw : 36 ≤ v.span) (hd : d < 18)
    (hi : i < w.P) (hj : j < w.P) (hti : w.label i = v.layerAt s d)
    (htj : w.label j = v.layerAt s d) (h : w.clock i + 4 ≤ w.clock j) :
    u.pad (v.layerAt s d) (w.clock i) + 4 ≤ u.pad (v.layerAt s d) (w.clock j) := by
  have hi' := u.reserve hw hd hi hti
  have hj' := u.reserve hw hd hj htj
  have hp := w.cap
  rw [u.clock_lap hti, u.clock_lap htj] at h
  have hh : (H : Int) = 134 := by rw [u.base]; rfl
  rw [u.pad_lap hti, u.pad_lap htj, hh]
  by_cases he : u.lap i = u.lap j
  · rw [he] at h ⊢
    omega
  by_cases hl : u.lap i < u.lap j
  · omega
  have hm := Int.mul_le_mul_of_nonneg_left (show u.lap j+1 ≤ u.lap i by omega)
    (show 0 ≤ (w.P : Int) by omega)
  rw [Int.mul_add, Int.mul_one] at hm
  omega

theorem small {i : Nat} (hi : i < w.P) :
    Small (u.pad (w.label i) (w.clock i)) := by
  have hq := u.live
  have hp := w.cap
  have hh : (H : Int) = 134 := by rw [u.base]; rfl
  have hx := wordPos_bounds w.read i
  have hy := w.altitude hi
  rw [pad_eq, phase_div (by omega) (by omega) (by omega), hh]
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
end LangtonsAnt.RankPorts.Far
