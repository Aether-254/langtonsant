import BasinChannelMenu

/-!
# Exact scheduling of the exceptional bounce

No unobserved western motion can intervene. In the lower frame a
return at level three forces the next entrance two moves later, at
level four. In the upper frame an entrance at level six requires a
return two moves earlier, at level five. Other returns at level five
need not be followed by such an entrance.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone

variable {s : State} {X y : Int} {t j : Nat}

theorem Trip.lower (h : Trip s X t j) (b : Bounce s false X y)
    (hw : level s (base 9 false y) t=3) :
    j=t+2 ∧ level s (base 9 false y) j=4 ∧
      (run s t).pos=(X-1,sign false (y+3)) := by
  have hp : (run s t).pos=(X-1,sign false (y+3)) := by
    apply Prod.ext h.out.here
    simp [level,base,sign] at hw ⊢
    omega
  obtain ⟨k,hk,_,_,hu,hv,_⟩ := b t hp
  simp only [Bool.false_eq_true,ite_false] at hk hu hv
  have hi := h.later
  have he : j=k+3 := by
    by_cases hn : j=k+2
    · have := h.back.here
      rw [hn,hu] at this
      dsimp at this
      omega
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro hg
    have := h.west (k+3) (by omega) hg
    rw [hv] at this
    exact Int.lt_irrefl _ this
  refine ⟨by omega,?_,hp⟩
  rw [level,he,hv]
  simp [sign,base]
  omega

theorem Trip.upper (h : Trip s X t j) (b : Bounce s true X y)
    (he : level s (base 9 true y) j=6) :
    j=t+2 ∧ level s (base 9 true y) t=5 ∧
      (run s (j-1)).pos=(X-1,sign true (y+3)) := by
  obtain ⟨k,hk,h₀,h₁,h₂⟩ := h.back.previous b he
  have hi := h.later
  have ht : t=k+1 := by
    by_cases hn : t=k+2
    · have := h.out.came
      rw [hn,show k+2-1=k+1 by omega,h₁,Prod.mk.injEq] at this
      omega
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_gt
    intro hg
    have := h.west k (by omega) (by omega)
    rw [h₀] at this
    exact Int.lt_irrefl _ this
  refine ⟨by omega,?_,by rw [show j-1=k+2 by omega];exact h₂⟩
  rw [level,ht,h₁]
  simp [sign,base]
  omega

end LangtonsAnt.Basin.Cape.Channel
