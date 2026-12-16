import BasinCapeSplit
import WidthTenConjecture

/-!
# Axial diameter, globally and on a suffix

Cap s w quantifies over all pairs of query times on one common
row or column. Tail s w requires this only after some time. These
are not upper bounds on distances between arbitrary pairs.
-/
namespace LangtonsAnt.Basin.Reed
open Grid Cone

def Cap (s : State) (w : Nat) : Prop :=
  ∀ i j, ¬Cape.Apart (w+1) (run s i).pos (run s j).pos

def Tail (s : State) (w : Nat) : Prop := ∃ T, Cap (run s T) w

def Angle (s : State) (q : Bool) (A : Int) : Prop :=
  ∀ ⦃x y z t⦄, A≤x → x≤t → At s q x y → At s q t z → x+y≤t+z+13

variable {s : State} {w : Nat}

theorem tail_iff : Tail s w ↔
    ∃ T, ∀ i j, T≤i → T≤j → ¬Cape.Apart (w+1) (run s i).pos (run s j).pos := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T,?_⟩
    intro i j hi hj
    have := h (i-T) (j-T)
    rwa [←run_add,←run_add,show T+(i-T)=i by omega,show T+(j-T)=j by omega] at this
  rintro ⟨T,h⟩
  refine ⟨T,?_⟩
  intro i j
  rw [←run_add,←run_add]
  exact h _ _ (by omega) (by omega)

theorem standard_tail (hs : EventuallyStandard s) (hw : 10≤w) : Tail s w := by
  obtain ⟨r,B,T,h⟩ := WidthTen.standard_captured_ten hs
  refine tail_iff.mpr ⟨T,?_⟩
  intro i j hi hj
  have h₀ := h i hi
  have h₁ := h j hj
  rw [rotate_run] at h₀ h₁
  cases r <;> simp only [rotateState,rotatePoint,weight,Cape.Apart] at * <;> omega

theorem Cap.rotate (h : Cap s w) (r : Direction) : Cap (rotateState r s) w := by
  intro i j
  rw [rotate_run,rotate_run]
  have hn := h i j
  cases r <;> simp only [rotateState,Cape.Apart,rotatePoint] at * <;> omega

theorem Cap.thin (h : Cap s w) : Thin s w := by
  rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
  have hn := h i j
  rw [hi,hj] at hn
  exact Int.le_of_not_gt fun hg => hn (.inl ⟨rfl,show w+1≤(z-y).natAbs by omega⟩)

theorem Cap.clear_rows (h : Cap s w) (ys : List Int) :
    ∃ A : Int, ∀ x y : Int, A≤x → y∈ys → ¬Seen s x y := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨A,ha⟩ := ih
    by_cases hh : ∃ x, Seen s x y
    · obtain ⟨x,i,hi⟩ := hh
      refine ⟨max A (x+w+1),?_⟩
      intro z a hz hy hu
      rcases List.mem_cons.mp hy with rfl|hy
      · obtain ⟨j,hj⟩ := hu
        have hn := h i j
        rw [hi,hj] at hn
        exact hn (.inr ⟨rfl,show w+1≤(z-x).natAbs by omega⟩)
      · exact ha z _ (by omega) hy hu
    refine ⟨A,?_⟩
    intro z a hz hy hu
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hh ⟨z,hu⟩
    · exact ha z _ hz hy hu

theorem Cap.far (h : Cap s w) (he : East s) : ∃ q, Far s q := by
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

end LangtonsAnt.Basin.Reed
