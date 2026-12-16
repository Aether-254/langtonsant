import OddGeometry

/-!
# A finite obstruction without any initial width constraint.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

variable {s : State} {X Y : Int} {q : Nat}

theorem Certified.impossible (hc : Certified q) (ho : q%2=1) (hcap : q≤119)
    (h : Scene q s X Y) : False := by
  obtain ⟨d,hd,he,hp⟩ := h.lag ho
  have hf : Fits X Y s.board 0 := Fits.blank h.blank
  have heq : s.pos=point X Y 3 (4+d) := by
    rw [hp];unfold point;apply Prod.ext <;> dsimp only <;> omega
  apply scan_sound (h.inBounds (by omega) hcap) hf (by decide) heq
  rw [h.east]
  exact hc d hd he

variable {v : View} {t m : Nat}

/-- Seven equally spaced marks are already impossible once the two
historical axes have the specified breadth. -/
theorem Certified.wide_exclusion (hc : Certified q) (ho : q%2=1) (hcap : q≤119)
    (hl : v.Legit) (hw : v.Broad t q) (p : v.Gaps t q 6) : False := by
  obtain ⟨w,u,p',hl',hw',hd,he⟩ := p.corner ho hl hw
  exact hc.impossible ho hcap (realize (by omega) p' hl' hw' hd he)

private theorem pair_growth (ho : q%2=1) (p : v.Gaps t q (m+2)) :
    v.spanX t+1≤v.spanX (t+q+q) := by
  by_cases h : (v.facing t).horizontal=true
  · rw [←v.progress_step p.first h];apply View.span_mono;omega
  have hd : (v.facing (t+q)).horizontal=true := by
    rw [v.odd_shift t ho,Bool.eq_false_iff.mpr h];rfl
  have h₀ := v.span_mono (show t≤t+q by omega)
  have h₁ := v.span_mono (show t+q+1≤t+q+q by omega)
  have h₂ := v.progress_step p.tail.first hd
  omega

/-- With shorter initial spans, charge at most two gaps to each
missing unit on the narrower axis. -/
theorem Certified.finite_exclusion (hc : Certified q) (ho : q%2=1) (hcap : q≤119)
    (hl : v.Legit) (hx : q≤v.spanX t+m) (hy : q≤v.yaw.spanX t+m)
    (p : v.Gaps t q (2*m+6)) : False := by
  induction m generalizing t with
  | zero => exact hc.wide_exclusion ho hcap hl ⟨hx,hy⟩ p
  | succ m ih =>
    rw [show 2*(m+1)+6=2*m+6+2 by omega] at p
    have h₀ := pair_growth ho p
    have h₁ := pair_growth ho p.yaw
    exact ih (t:=t+q+q) (by omega) (by omega) p.tail.tail

theorem Certified.exclusion (hc : Certified q) (ho : q%2=1) (hcap : q≤119)
    (hl : v.Legit) (p : v.Gaps t q (2*q+6)) : False :=
  hc.finite_exclusion ho hcap hl (by omega) (by omega) p

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Certified.impossible
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Certified.wide_exclusion
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Certified.finite_exclusion
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Certified.exclusion
