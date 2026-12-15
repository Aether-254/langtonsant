import CyanSchedule

/-!
# A short lower-wall traffic profile

The extra stage of `six` is not used to infer anything about
physical row seven. It just reads the terminal even charge at six.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open Packed Word104
variable {P : Nat} {r : Nat → Bool}

def even (P : Nat) (r : Nat → Bool) (s : Bool) (n : Nat) :=
  (List.range P).countP fun i => decide (heightAt P r s i < n) &&
    decide (outDir r i = towards s false)

theorem even_eq (w : Word) (s : Bool) (n : Nat) :
    even w.P w.read s n = w.cost s n false := rfl

theorem six_profile (hv : six.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 6≤layerWidth P r) :
    15 ≤ charge P r false 6 ∧ (charge P r false 6≤16 → even P r false 6=6) := by
  by_cases hb : charge P r false 6≤16
  · obtain ⟨w,rfl,rfl,hs,he,hH⟩ := Trial.choose_at h hd false 6 horizon hw
    rw [← w.mass_charge] at hb
    have ht : w.Projectable := by
      rw [w.project_iff (by omega),hs,he,hH]
      have hm := w.mass_step false 5
      rw [show 5+1=6 by decide] at hm
      change 2*(w.mass false 6+w.cross false 5)+4≤148
      omega
    have ho : six.Admissible w := by
      intro c hc _ _
      have hu : c.depth<6 := by omega
      simp only [Sweep.probe,six,hu,↓reduceIte]
      exact ⟨trivial,by omega,hb⟩
    obtain ⟨_,c,hc,ha,ho,hg⟩ := Trial.pass hv hH hs.symm ht (by omega) (by decide) ho
    rw [even_eq,← w.mass_charge,Word.mass]
    rw [he] at hc ha ho
    change c.even=w.cost false 6 false at ha
    change c.oddCost=w.cost false 6 true at ho
    simp [six,hc,ha,ho] at hg
    omega
  · omega

theorem seven_lower (hv : seven.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 7≤layerWidth P r) : 23≤charge P r false 7 :=
  projected_charge (q:=seven) hv h hd hw (by decide) (by decide) (by decide)

end LangtonsAnt.RankPorts.TwinWall.Cyan
