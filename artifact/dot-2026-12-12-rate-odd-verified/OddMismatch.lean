import OddCompare

/-!
# A width-sensitive uniform separation in Hamming distance.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

variable {v : View} {t p n : Nat}

/-- Potential for initially narrow enclosures. -/
def slack (v : View) (t : Nat) : Nat :=
  (23-min (v.spanX t) (v.yaw.spanX t)+2)/3

private theorem slack_anti (v : View) {u : Nat} (h : t≤u) :
    slack v u≤slack v t := by
  have hx := v.span_mono h
  have hy := v.yaw.span_mono h
  unfold slack;omega

private theorem gains_two {m : Nat} (h : v.Gaps t 23 (m+2)) :
    v.spanX t+1≤v.spanX (t+46) := by
  by_cases hd : (v.facing t).horizontal=true
  · rw [←v.progress_step h.first hd];apply View.span_mono;omega
  have he : (v.facing (t+23)).horizontal=true := by
    rw [v.odd_shift t (by decide),Bool.eq_false_iff.mpr hd];rfl
  have h₀ := v.span_mono (show t≤t+23 by omega)
  have h₁ := v.span_mono (show t+23+1≤t+46 by omega)
  have h₂ := v.progress_step h.tail.first he
  omega

private theorem gains (h : v.Gaps t 23 6) :
    v.spanX t+3≤v.spanX (t+138) := by
  have h₀ := gains_two h
  have h₁ := gains_two h.tail.tail
  have h₂ := gains_two h.tail.tail.tail.tail
  rw [show t+23+23=t+46 by omega] at h₁
  rw [show t+23+23+23+23=t+46+46 by omega,show t+46+46+46=t+138 by omega] at h₂
  omega

theorem Six.panel (hc : Six) (hl : v.Legit) (t p : Nat) :
    1+slack v (t+161)≤errors v t p 161+slack v t := by
  have ha := slack_anti v (Nat.le_add_right t 161)
  by_cases h : errors v t p 161=0
  · obtain ⟨u,hu,hg⟩ := matching_gaps (m:=6) h
    have hn : ¬v.Broad (t+u) 23 := fun hw =>
      (six_iff.mp hc).wide_exclusion (by decide) (by decide) hl hw hg
    have hc' := slack_anti v (show t≤t+u by omega)
    have he := slack_anti v (show t+u+138≤t+161 by omega)
    have hx := gains hg
    have hy := gains hg.yaw
    have hd : 1+slack v (t+u+138)≤slack v (t+u) := by
      unfold View.Broad at hn
      unfold slack;omega
    omega
  omega

theorem Six.distance (hc : Six) (hl : v.Legit) (t p n : Nat) :
    n/161+slack v (t+n)≤errors v t p n+slack v t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<161
    · have := slack_anti v (Nat.le_add_right t n);omega
    have hp := hc.panel hl (t+(n-161)) (p+(n-161))
    have hm := ih (n-161) (by omega)
    have he := errors_add v t p (n-161) 161
    rw [show n-161+161=n by omega] at he
    rw [show t+(n-161)+161=t+n by omega] at hp
    omega

theorem Six.uniform (hc : Six) (hl : v.Legit) (t p n : Nat) :
    n/161≤errors v t p n+8 := by
  have hh := hc.distance hl t p n
  have : slack v t≤8 := by unfold slack;omega
  omega

theorem Six.broad (hc : Six) (hl : v.Legit) (hw : v.Broad t 23) (p n : Nat) :
    n/161≤errors v t p n := by
  have hh := hc.distance hl t p n
  have : slack v t=0 := by unfold View.Broad at hw;unfold slack;omega
  omega

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.panel
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.distance
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.uniform
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.broad
