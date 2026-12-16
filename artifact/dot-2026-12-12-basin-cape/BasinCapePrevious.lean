import BasinCapeCorner
import BasinConeOrigin

/-!
# Restoration within three previous columns

A lowest signed point at X is a low corner if the preceding column
has no height ≤y+1. For a jump of two, forcing an additional point
at X−2 suffices. For a jump of three the preceding point at y+3 has
to occur *twice* under Lift. This forces the western point at X−2.
Its checkerboard tag forces one more point, restoring the rank.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

def Lift (s : State) (q : Bool) (A : Int) : Prop :=
  ∀ ⦃X y⦄, A≤X → At s q X y →
    (∃ z, At s q (X-1) z ∧ z≤y+2) ∨ ¬Once s q (X-1) (y+3)

def Previous (s : State) (q : Bool) (X y : Int) : Prop :=
  (∃ z, At s q (X-1) z ∧ z≤y+1) ∨
  (At s q (X-1) (y+2) ∧ At s q (X-2) (y+2)) ∨
  (At s q (X-1) (y+3) ∧ At s q (X-2) (y+3) ∧
    (At s q (X-2) (y+2) ∨ At s q (X-3) (y+3)))

variable {s : State} {A X y z : Int} {q : Bool}

theorem previous_two (hs : s.pos.1<X-1) (hc : Clear s (X-1)) (h : Mark s q X y)
    (h₀ : ∀ z, At s q (X-1) z → y+2≤z) (h₁ : At s q (X-1) (y+2)) :
    At s q (X-2) (y+2) := by
  apply Classical.byContradiction
  intro hn
  have hm : Mark s q (X-1) (y+2) :=
    marked h₁ hs hc (.inl ⟨fun h => by have := h₀ _ h;omega,
      by rwa [show X-1-1=X-2 by omega]⟩)
  cases q <;> simp [Mark,sign] at h hm <;> omega

theorem previous_three (hs : s.pos.1<X-2) (hc : Clear s (X-2))
    (h : Mark s q X y) (h₁ : At s q (X-2) (y+3)) :
    At s q (X-2) (y+2) ∨ At s q (X-3) (y+3) := by
  apply Classical.byContradiction
  intro hn
  have hm : Mark s q (X-2) (y+3) :=
    marked h₁ hs hc (.inl ⟨fun hh => hn (.inl (by rwa [show y+2=y+3-1 by omega])),
      fun hh => hn (.inr (by rwa [show X-3=X-2-1 by omega]))⟩)
  cases q <;> simp [Mark,sign] at h hm <;> omega

theorem Lift.previous (l : Lift s q A) (ha : A≤X)
    (hs : s.pos.1<X-2) (hc : Clear s (X-2))
    (hp : At s q X y) (hm : ∀ z, At s q X z → y≤z) : Previous s q X y := by
  by_cases he : ∃ z, At s q (X-1) z ∧ z≤y+1
  · exact .inl he
  have h₀ (z) (hz : At s q (X-1) z) : y+2≤z :=
    Int.le_of_not_gt fun hg => he ⟨z,hz,by omega⟩
  have h : Mark s q X y := marked hp (by omega) (fun p h => hc _ (by omega))
    (.inl ⟨fun h => by have := hm _ h;omega,fun h => by have := h₀ _ h;omega⟩)
  right
  by_cases h2 : At s q (X-1) (y+2)
  · exact .inl ⟨h2,previous_two (by omega) (fun p h => hc _ (by omega)) h h₀ h2⟩
  right
  have hr : ¬Once s q (X-1) (y+3) := by
    rcases l ha hp with ⟨a,hu,hh⟩|hu
    · have := h₀ a hu
      exact False.elim (h2 (by rwa [show y+2=a by omega]))
    exact hu
  obtain ⟨i,j,_,hi,_⟩ := repeated hr
  have h₁ : At s q (X-2) (y+3) := by
    apply Classical.byContradiction
    intro hn
    apply hr
    apply low_once
    · intro h'
      rw [h'] at hs;dsimp at hs;omega
    · rwa [show y+3-1=y+2 by omega]
    · rwa [show X-1-1=X-2 by omega]
  exact ⟨⟨i,hi⟩,h₁,previous_three hs hc h h₁⟩

end LangtonsAnt.Basin.Cape
