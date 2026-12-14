import SlabUniform
import StripFourInkBound
import AxialNineCertified

/-!
# A toll for twelve rows

An upward or downward passage through twelve rows must query either
an initially black cell or a column outside any chosen nine. This
concerns only the crossed rows, permits arbitrary returns, and makes
no assumption on unqueried cells.
-/

namespace LangtonsAnt.Mouth.Pocket
open Local (beyond)

variable {X Y : Int} {s : State} {n W : Nat}

def paid (X : Int) (W : Nat) (s : State) (i : Nat) : Prop :=
  beyond X W (run s i).pos ∨ s.board (run s i).pos=true

theorem east (h₀ : s.pos.1<X) (h₁ : X+12≤(run s n).pos.1) (B : Int) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+12 ∧
      ((run s i).pos.2<B ∨ B+9≤(run s i).pos.2 ∨ s.board (run s i).pos=true) := by
  apply Classical.byContradiction
  intro hn
  let t : State := {s with board := fun p =>
    if X≤p.1 ∧ p.1<X+12 then false else s.board p}
  have he : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
    apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
    intro i hi
    change _ = if X≤(run s i).pos.1 ∧ (run s i).pos.1<X+12 then false else _
    split
    · rename_i h
      cases hb : s.board (run s i).pos with
      | false => rfl
      | true => exact False.elim (hn ⟨i,hi,h.1,h.2,Or.inr (Or.inr hb)⟩)
    · rfl
  have hu : X+12≤(run t n).pos.1 := by rw [←he n (by omega)]; exact h₁
  obtain ⟨i,hi,hl,hr,hb⟩ := AxialNine.Certified.fresh_square (s:=t) (B:=B) h₀
    (by intro p hx hy _ _; exact ite_eq_left ⟨hx,hy⟩) hu
  rw [←he i (by omega)] at hl hr hb
  exact hn ⟨i,hi,hl,hr,by omega⟩

theorem north (hw : W≤9) (h₀ : s.pos.2<Y) (h₁ : Y+12≤(run s n).pos.2) (X : Int) :
    ∃ i, i<n ∧ Y≤(run s i).pos.2 ∧ (run s i).pos.2<Y+12 ∧ paid X W s i := by
  have hr : Y+12≤(run (rotateState .east s) n).pos.1 := by rw [rotate_run]; exact h₁
  have := east (s:=rotateState .east s) h₀ hr (-X-8)
  simp only [rotate_run] at this
  simp [rotateState,rotatePoint,inverseRotation] at this
  obtain ⟨i,hi,hl,hu,hb⟩ := this
  refine ⟨i,hi,hl,hu,?_⟩
  unfold paid beyond
  rcases hb with he|he|he
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr he

theorem south (hw : W≤9) (h₀ : -s.pos.2<Y) (h₁ : Y+12≤-(run s n).pos.2) (X : Int) :
    ∃ i, i<n ∧ Y≤-(run s i).pos.2 ∧ -(run s i).pos.2<Y+12 ∧ paid X W s i := by
  have hr : Y+12≤(run (rotateState .west s) n).pos.1 := by rw [rotate_run]; exact h₁
  have := east (s:=rotateState .west s) h₀ hr X
  simp only [rotate_run] at this
  simp [rotateState,rotatePoint,inverseRotation] at this
  obtain ⟨i,hi,hl,hu,hb⟩ := this
  refine ⟨i,hi,hl,hu,?_⟩
  unfold paid beyond
  rcases hb with he|he|he
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr he

end LangtonsAnt.Mouth.Pocket
