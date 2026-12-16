import BasinConeSlope
import BasinGridRows

/-!
# An unbounded quadrant and its transverse frame

The choice of a sign is by cofinality in space, not by an unstated
eventual escape in time. Reversing the sign for the transverse frame
is essential. The turn dynamics themselves are only quarter-turned.
-/
namespace LangtonsAnt.Basin.Cone
open Grid

def Far (s : State) (q : Bool) :=
  ∀ D : Int, ∃ x y : Int, D≤x ∧ y≤ -D ∧ At s q x y

def Pair (p u : Point) : Prop :=
  (p.1=u.1 ∧ 9≤(u.2-p.2).natAbs) ∨ (p.2=u.2 ∧ 9≤(u.1-p.1).natAbs)

def Tight (s : State) : Prop := ∀ i j, ¬Pair (run s i).pos (run s j).pos

variable {s : State} {A x y z : Int} {q : Bool}

theorem Tight.rotate (h : Tight s) (r : Direction) : Tight (rotateState r s) := by
  intro i j
  rw [rotate_run,rotate_run]
  have hn := h i j
  cases r <;> simp only [rotateState,Pair,rotatePoint] at * <;> omega

theorem Tight.thin (h : Tight s) : Thin s 8 := by
  rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
  have hn := h i j
  rw [hi,hj] at hn
  exact Int.le_of_not_gt fun hg => hn (.inl ⟨rfl,show 9≤(z-y).natAbs by omega⟩)

theorem Tight.clear_rows (h : Tight s) (ys : List Int) :
    ∃ A : Int, ∀ x y : Int, A≤x → y∈ys → ¬Seen s x y := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨A,ha⟩ := ih
    by_cases hh : ∃ x, Seen s x y
    · obtain ⟨x,i,hi⟩ := hh
      refine ⟨max A (x+9),?_⟩
      intro z a hz hy hu
      rcases List.mem_cons.mp hy with rfl|hy
      · obtain ⟨j,hj⟩ := hu
        have hn := h i j
        rw [hi,hj] at hn
        exact hn (.inr ⟨rfl,show 9≤(z-x).natAbs by omega⟩)
      · exact ha z _ (by omega) hy hu
    refine ⟨A,?_⟩
    intro z a hz hy hu
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hh ⟨z,hu⟩
    · exact ha z _ hz hy hu

theorem Tight.far (h : Tight s) (he : East s) : ∃ q, Far s q := by
  apply Classical.byContradiction
  intro hn
  have fail (q) : ∃ D : Int, ∀ x y : Int, D≤x → y≤ -D → ¬At s q x y := by
    have hu : ¬Far s q := fun hh => hn ⟨q,hh⟩
    simp only [Far,Classical.not_forall,not_exists,not_and] at hu
    exact hu
  obtain ⟨M,hm⟩ := fail false
  obtain ⟨N,hn⟩ := fail true
  let ys := (List.range (M+N+1).toNat).map fun i : Nat => (i:Int)-M
  obtain ⟨A,ha⟩ := h.clear_rows ys
  obtain ⟨i,hi⟩ := he (max A (max M N))
  let x := (run s i).pos.1
  let y := (run s i).pos.2
  have hu : Seen s x y := ⟨i,rfl⟩
  have h0 : -M<y := Int.lt_of_not_ge fun hy => hm x y (by unfold x;omega) hy hu
  have h1 : y<N := Int.lt_of_not_ge fun hy =>
    hn x (-y) (by unfold x;omega) (by omega) (by simpa [At,sign] using hu)
  exact ha x y (by unfold x;omega)
    (List.mem_map.mpr ⟨(y+M).toNat,List.mem_range.mpr (by omega),by omega⟩) hu

theorem transverse :
    At (rotateState (Grid.roll q) s) (!q) (-y) (-x) ↔ At s q x y := by
  rw [At,show sign (!q) (-x)=sign q x by cases q <;> simp [sign]]
  exact row_frame

theorem Far.turn (h : Far s q) : East (rotateState (Grid.roll q) s) := by
  intro B
  obtain ⟨x,y,_,hy,hu⟩ := h B
  obtain ⟨i,hi⟩ := row_frame.mpr hu
  exact ⟨i,by rw [hi];dsimp;omega⟩

end LangtonsAnt.Basin.Cone
