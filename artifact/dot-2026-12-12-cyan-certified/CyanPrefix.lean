import CyanSix
import TwinCuts

/-!
# The penultimate gate on a shorter clock

When the charge at eleven is small enough to threaten the twelve-cut
projection, first compress to eleven cuts only. The same checked tree
forces the gate on that shorter projection.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open Packed
variable {P a : Nat} {r : Nat → Bool}

theorem admit_eleven {w : Word} (he : w.depth=11)
    (h₉ : w.mass true 9 ≤ a) (h₁₀ : w.mass true 10 ≤ a+9)
    (h₁₁ : w.mass true 11 ≤ a+17) :
    (upper a).Admissible w := by
  intro c hc _ _
  by_cases h : c.depth<9
  · simp only [Sweep.probe,upper,liftCap,h,↓reduceIte]
    exact ⟨trivial,by omega,h₉⟩
  by_cases h' : c.depth=9
  · simp [Sweep.probe,upper,liftCap,h',he,h₁₀]
  · have hu : c.depth=10 := by omega
    simp [Sweep.probe,upper,liftCap,hu,he,h₁₁]

theorem eleven (hv : (upper a).work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) (hw : 11≤layerWidth P r)
    (h₉ : charge P r true 9 ≤ a) (h₁₀ : charge P r true 10 ≤ a+9)
    (h₁₁ : charge P r true 11 ≤ a+17) :
    49 ≤ charge P r true 11 ∧ (charge P r true 11=49 → even P r true 11≤29) := by
  by_cases hk : charge P r true 11 ≤ 49
  · obtain ⟨w,rfl,rfl,hs,he,hH⟩ := Trial.choose_at h hd true 11 horizon hw
    have hl := upper_nine w.ok w.drift (by omega)
    rw [← w.mass_charge] at h₉ h₁₀ h₁₁ hk hl
    have ht : w.Projectable := by
      rw [w.project_iff (by omega),hs,he,hH]
      have hm := w.mass_step true 10
      rw [show 10+1=11 by decide] at hm
      have hy := w.mass_gap true (d:=9) (n:=10) (by decide)
        (by have : (w.span:Int)=layerWidth w.P w.read := w.span_cast;omega)
      change 2*(w.mass true 11+w.cross true 10)+4≤148
      omega
    obtain ⟨_,c,hc,ha,ho,hg⟩ := Trial.pass hv hH hs.symm ht (by omega) (by change 0<12;decide)
      (admit_eleven he h₉ h₁₀ h₁₁)
    rw [even_eq,← w.mass_charge,Word.mass]
    rw [he] at hc ha ho
    change c.even=w.cost true 11 false at ha
    change c.oddCost=w.cost true 11 true at ho
    simp [upper,gate,hc,ha,ho] at hg
    omega
  · omega

theorem admit_twelve {w : Word} (he : w.depth=12)
    (h₉ : w.mass true 9 ≤ a) (h₁₀ : w.mass true 10 ≤ a+9)
    (h₁₁ : w.mass true 11 ≤ a+17) (h₁₂ : w.mass true 12 ≤ a+25)
    (ha : a≤36) (hx : 60≤w.mass true 12 → w.mass true 12=w.cost true 12 false+31) :
    (upper a).Admissible w := by
  intro c hc hm _
  by_cases h : c.depth<9
  · simp only [Sweep.probe,upper,liftCap,h,↓reduceIte]
    exact ⟨trivial,by omega,h₉⟩
  by_cases h' : c.depth=9
  · simp [Sweep.probe,upper,liftCap,h',he,h₁₀]
  by_cases h'' : c.depth=10
  · simp [Sweep.probe,upper,liftCap,h'',he,h₁₁]
  have hu : c.depth=11 := by omega
  change c.even=w.cost true c.depth false at hm
  rw [hu] at hm
  have hz : w.cost true 12 false=w.cost true 11 false := by
    simpa [odd] using w.cost_step true 11 false
  simp [Sweep.probe,upper,liftCap,hu,he]
  split <;> omega

theorem reject (hv : (upper a).work.good) (ha : a≤36)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) (hw : 12≤layerWidth P r)
    (h₉ : charge P r true 9 ≤ a) (h₁₀ : charge P r true 10 ≤ a+9)
    (h₁₁ : charge P r true 11 ≤ a+17) (h₁₂ : charge P r true 12 ≤ a+25)
    (hx : 60≤charge P r true 12 → charge P r true 12=even P r true 12+31) :
    False := by
  have hg := eleven hv h hd (by omega) h₉ h₁₀ h₁₁
  obtain ⟨w,rfl,rfl,hs,he,hH⟩ := Trial.choose_at h hd true 12 horizon hw
  rw [even_eq,← w.mass_charge] at hx hg
  rw [← w.mass_charge] at h₉ h₁₀ h₁₁ h₁₂
  have ht : w.Projectable := by
    rw [w.project_iff (by omega),hs,he,hH]
    have hm := w.mass_step true 11
    rw [show 11+1=12 by decide] at hm
    have hz : w.cost true 12 false=w.cost true 11 false := by
      simpa [odd] using w.cost_step true 11 false
    change 2*(w.mass true 12+w.cross true 11)+4≤148
    omega
  have hup := (Trial.pass hv hH hs.symm ht (by omega) (by change 0<12;decide)
    (admit_twelve he h₉ h₁₀ h₁₁ h₁₂ ha hx)).1
  change w.depth<12 at hup
  omega

end LangtonsAnt.RankPorts.TwinWall.Cyan
