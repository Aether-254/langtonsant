import TenBarrier
import PocketUniform

/-!
# A toll for each aligned twenty-row passage

The toll is paid at a queried exterior cell or an initially black
queried cell. Replacing unqueried board cells by white is safe by the
previous query-replay lemma. For successive passages the alignment
does not change, because the step size is even.
-/

namespace LangtonsAnt.AxialTen

def AlignedBarrier : Prop :=
  ∀ {X B : Int} {s : State} {n : Nat}, s.pos.1<X →
    (∀ p : Point, X≤p.1 → p.1<X+20 → B≤p.2 → p.2<B+10 → s.board p=false) →
    (X+B+1)%2=axisParity s →
    (∀ i, i<n → X≤(run s i).pos.1 → (run s i).pos.1<X+20 →
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+10) →
    (run s n).pos.1<X+20

theorem aligned_barrier {T : Table} (h : T.Checked) (he : T.width=20) : AlignedBarrier := by
  intro X B s n
  have hh := @prefix_barrier T X B s n h
  rw [he] at hh
  exact hh

end LangtonsAnt.AxialTen

namespace LangtonsAnt.Mouth.Pocket.Ten
open AxialTen (AlignedBarrier)
open Local (beyond)

variable {X Y : Int} {s : State} {n W : Nat}

theorem east (h : AlignedBarrier) (h₀ : s.pos.1<X) (h₁ : X+20≤(run s n).pos.1)
    {B : Int} (hp : (X+B+1)%2=axisParity s) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+20 ∧
      ((run s i).pos.2<B ∨ B+10≤(run s i).pos.2 ∨ s.board (run s i).pos=true) := by
  apply Classical.byContradiction
  intro hn
  let t : State := {s with board := fun p =>
    if X≤p.1 ∧ p.1<X+20 then false else s.board p}
  have he : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
    apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
    intro i hi
    change _ = if X≤(run s i).pos.1 ∧ (run s i).pos.1<X+20 then false else _
    split
    · rename_i hh
      cases hb : s.board (run s i).pos with
      | false => rfl
      | true => exact False.elim (hn ⟨i,hi,hh.1,hh.2,Or.inr (Or.inr hb)⟩)
    · rfl
  have hu : X+20≤(run t n).pos.1 := by rw [←he n (by omega)]; exact h₁
  apply Int.not_lt_of_ge hu
  apply h (s:=t) (B:=B) h₀ (by intro p hx hy _ _; exact ite_eq_left ⟨hx,hy⟩) hp
  intro i hi hl hr
  rw [←he i (by omega)] at hl hr ⊢
  have hbad : ¬ ((run s i).pos.2<B ∨ B+10≤(run s i).pos.2) := by
    rintro (hy | hy)
    · exact hn ⟨i,hi,hl,hr,Or.inl hy⟩
    · exact hn ⟨i,hi,hl,hr,Or.inr (Or.inl hy)⟩
  omega

def parity (s : State) := axisParity (rotateState .east s)

theorem parity_west (s : State) : axisParity (rotateState .west s)=parity s := by
  cases hd : s.dir <;>
    simp [parity,axisParity,weight,rotateState,rotatePoint,rotateDir,hd,
      Direction.left, Direction.right, Direction.horizontal] <;> omega

theorem north (h : AlignedBarrier) (hw : W≤10) (h₀ : s.pos.2<Y)
    (h₁ : Y+20≤(run s n).pos.2) (hp : (Y-X)%2=parity s) :
    ∃ i, i<n ∧ Y≤(run s i).pos.2 ∧ (run s i).pos.2<Y+20 ∧ paid X W s i := by
  have hr : Y+20≤(run (rotateState .east s) n).pos.1 := by rw [rotate_run]; exact h₁
  have hp' : (Y+(-X-9)+1)%2=axisParity (rotateState .east s) := by
    unfold parity at hp;omega
  have := east h (s:=rotateState .east s) h₀ hr hp'
  simp only [rotate_run] at this
  simp [rotateState,rotatePoint,inverseRotation] at this
  obtain ⟨i,hi,hl,hu,hb⟩ := this
  refine ⟨i,hi,hl,hu,?_⟩
  unfold paid beyond
  rcases hb with he|he|he
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr he

theorem south (h : AlignedBarrier) (hw : W≤10) (h₀ : -s.pos.2<Y)
    (h₁ : Y+20≤-(run s n).pos.2) (hp : (Y+X+1)%2=parity s) :
    ∃ i, i<n ∧ Y≤-(run s i).pos.2 ∧ -(run s i).pos.2<Y+20 ∧ paid X W s i := by
  have hr : Y+20≤(run (rotateState .west s) n).pos.1 := by rw [rotate_run]; exact h₁
  have := east h (s:=rotateState .west s) h₀ hr (hp.trans (parity_west s).symm)
  simp only [rotate_run] at this
  simp [rotateState,rotatePoint,inverseRotation] at this
  obtain ⟨i,hi,hl,hu,hb⟩ := this
  refine ⟨i,hi,hl,hu,?_⟩
  unfold paid beyond
  rcases hb with he|he|he
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr he

end LangtonsAnt.Mouth.Pocket.Ten
