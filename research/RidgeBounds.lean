import RidgeSpectrum
import RampPrice
import BrinkPrice
import LinearWordTube

namespace LangtonsAnt.Oblique
open Tilt

variable {a b W : Nat}

abbrev Ridge.Bounds (a b W : Nat) := Ridge.Costs (min a b) (delta a b) W

theorem Ramp.Bounds.ridge (h : Ramp.Bounds a b W) (hi : Brink.Price a b W) :
    Ridge.Bounds a b W := by
  refine ⟨hi,?_⟩
  have he : min a b + delta a b = max a b := by unfold delta;omega
  have hg : Nat.gcd (2*max a b) (delta a b) = Nat.gcd (2*min a b) (delta a b) := by
    simpa only [he] using CrownIsolation.normalize (min a b) (delta a b)
  change 14*max a b ≤ W+6*delta a b+Nat.gcd (2*max a b) (delta a b) ∨
    16*max a b ≤ W+13*delta a b+Nat.gcd (2*max a b) (delta a b) at h
  rw [hg] at h
  omega

namespace Ridge

theorem equality (h : Bounds a b W) (hn : a ≠ b) (hw : 9*W ≤ 140*min a b) :
    ∃ m, 0 < m ∧ min a b=9*m ∧ max a b=11*m ∧ W=140*m := by
  obtain ⟨m,hm,h₁,h₂,h₃⟩ := (h.gap (by unfold delta;omega)).2 hw
  unfold delta at h₂
  exact ⟨m,hm,h₁,by omega,h₃⟩

theorem next_floor (h : Bounds a b W) (hn : a ≠ b) (h9 : 11*min a b ≠ 9*max a b) :
    78*min a b ≤ 5*W ∧
    (5*W ≤ 78*min a b → ∃ m, 0 < m ∧ min a b=5*m ∧ max a b=6*m ∧ W=78*m) := by
  have hc : 0 < delta a b := by unfold delta;omega
  obtain ⟨hl,he⟩ := h.next hc (by unfold delta;omega)
  refine ⟨hl,fun hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := he hw
  exact ⟨_,hc,h₁,by unfold delta at *;omega,h₂⟩

theorem two_rays (h : Bounds a b W) (hn : a ≠ b) (hw : 11*W < 172*min a b) :
    (∃ m, 0 < m ∧ min a b=9*m ∧ max a b=11*m ∧ 140*m ≤ W) ∨
    (∃ m, 0 < m ∧ min a b=5*m ∧ max a b=6*m ∧ 78*m ≤ W) := by
  have hc : 0 < delta a b := by unfold delta;omega
  rcases h.two hc hw with ⟨m,h₁,h₂,h₃⟩ | ⟨he,hl⟩
  · unfold delta at hc h₂
    exact .inl ⟨m,by omega,h₁,by omega,h₃⟩
  · exact .inr ⟨_,hc,he,by unfold delta at *;omega,hl⟩

end Ridge

#print axioms Ramp.Bounds.ridge
#print axioms Ridge.equality
#print axioms Ridge.next_floor
#print axioms Ridge.two_rays

end LangtonsAnt.Oblique
