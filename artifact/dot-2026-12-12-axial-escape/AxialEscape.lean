import AxialRectangle

/-!
# Polynomial escape from an axis-aligned strip

An orbit on any initial board can spend at most

    D * H * (4 * (4*D+1)^((H+1)/2) - 4)

consecutive steps inside a D-column, H-row box. This applies to windows
starting at arbitrary times, with no initial whiteness or period assumption.
The exponent on visits per site uses the nearer of the two horizontal walls.
-/
namespace LangtonsAnt.AxialCurrent
open DiagonalStrip

variable {s : State} {n D H : Nat} {X Y : Int}

theorem no_visits {q : Point} (h : ∀ j < n, (run s j).pos ≠ q) :
    (visitTimes s q n).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨hj,hp⟩ := mem_visitTimes.mp hj
  exact h j hj hp

theorem upper_walls {p : Point} {d w : Nat}
    (h : ∀ j < n, (run s j).pos.1 < X ∧ (run s j).pos.2 < Y)
    (hx : X ≤ p.1+d) (hy : Y ≤ p.2+w) : Walls s n p d w 0 := by
  constructor
  · intro q hq _ _
    apply Nat.le_of_eq
    apply no_visits
    intro j hj he
    have := (h j hj).1
    rw [he] at this; omega
  · intro q hq _ _
    apply Nat.le_of_eq
    apply no_visits
    intro j hj he
    have := (h j hj).2
    rw [he] at this; omega

theorem upper_polynomial (p : Point)
    (h : ∀ j < n, (run s j).pos.1 < X ∧ (run s j).pos.2 < Y)
    (hx : X ≤ p.1+D) (hy : Y ≤ p.2+H) :
    (visitTimes s p n).length + 4 ≤ 4*(4*D+1)^H :=
  (upper_walls h hx hy).polynomial (Nat.le_refl _)

theorem visits_halfturn (s : State) (p : Point) (n : Nat) :
    visitTimes (rotateState .south s) (rotatePoint .south p) n = visitTimes s p n := by
  unfold visitTimes
  apply congrArg (fun f : Nat → Bool => (List.range n).filter f)
  funext j
  rw [rotate_run]
  have hi : rotatePoint .south (run s j).pos = rotatePoint .south p ↔
      (run s j).pos = p := by
    refine ⟨fun he => ?_,fun he => by rw [he]⟩
    simpa using congrArg (rotatePoint (inverseRotation .south)) he
  simp only [rotateState,hi]

def Box (s : State) (n : Nat) (X Y : Int) (D H : Nat) : Prop :=
  ∀ j < n, X ≤ (run s j).pos.1 ∧ (run s j).pos.1 < X+D ∧
    Y ≤ (run s j).pos.2 ∧ (run s j).pos.2 < Y+H

theorem Box.local_time (h : Box s n X Y D H) (p : Point) :
    (visitTimes s p n).length + 4 ≤ 4*(4*D+1)^((H+1)/2) := by
  by_cases hv : visitTimes s p n = []
  · rw [hv,List.length_nil,Nat.zero_add]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hv
  obtain ⟨hi,hp⟩ := mem_visitTimes.mp hi
  have hb := h i hi
  rw [hp] at hb
  by_cases hu : Y+H ≤ p.2 + ↑((H+1)/2)
  · apply upper_polynomial p (X:=X+D) (Y:=Y+H) _ (by omega) hu
    intro j hj
    exact ⟨(h j hj).2.1,(h j hj).2.2.2⟩
  · rw [← visits_halfturn]
    apply upper_polynomial _ (X:=1-X) (Y:=1-Y)
    · intro j hj
      have := h j hj
      rw [rotate_run]
      simp only [rotateState,rotatePoint]
      omega
    · simp only [rotatePoint]; omega
    · simp only [rotatePoint]; omega

private theorem flat_count {α β : Type} (xs : List α) (f : α → List β)
    (K : Nat) (h : ∀ a, (f a).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Sum the local times over a finite rectangle. -/
theorem Box.total_of_local (h : Box s n X Y D H) {K : Nat}
    (hv : ∀ p : Point, (visitTimes s p n).length ≤ K) :
    n ≤ D*H*K := by
  let entries (a b : Nat) := visitTimes s (X+a,Y+b) n
  let col (a : Nat) := (List.range H).flatMap (entries a)
  have hs : List.range n ⊆ (List.range D).flatMap col := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hb := h j hj'
    let a := ((run s j).pos.1-X).toNat
    let b := ((run s j).pos.2-Y).toNat
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by dsimp [a];omega),?_⟩
    refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by dsimp [b];omega),?_⟩
    apply mem_visitTimes.mpr
    refine ⟨hj',?_⟩
    apply Prod.ext <;> dsimp [a,b] <;> omega
  have hc : ∀ a, (col a).length ≤ H*K := by
    intro a
    have hf := flat_count (List.range H) (entries a) K (fun _ => hv _)
    rwa [List.length_range] at hf
  have hh := Nat.le_trans (List.nodup_range.length_le_of_subset hs)
    (flat_count (List.range D) col (H*K) hc)
  simpa only [List.length_range,Nat.mul_assoc] using hh

theorem Box.duration (h : Box s n X Y D H) :
    n ≤ D*H*(4*(4*D+1)^((H+1)/2)-4) := by
  apply h.total_of_local
  intro p
  have := h.local_time p
  omega

theorem window_escape (s : State) (T D H : Nat) (X Y : Int) :
    ∃ j ≤ D*H*(4*(4*D+1)^((H+1)/2)-4),
      (run s (T+j)).pos.1 < X ∨ X+D ≤ (run s (T+j)).pos.1 ∨
      (run s (T+j)).pos.2 < Y ∨ Y+H ≤ (run s (T+j)).pos.2 := by
  apply Classical.byContradiction
  intro hn
  let L := D*H*(4*(4*D+1)^((H+1)/2)-4)
  have hb : Box (run s T) (L+1) X Y D H := by
    intro j hj
    have hh : ¬ ((run s (T+j)).pos.1 < X ∨ X+D ≤ (run s (T+j)).pos.1 ∨
        (run s (T+j)).pos.2 < Y ∨ Y+H ≤ (run s (T+j)).pos.2) :=
      fun he => hn ⟨j,Nat.le_of_lt_succ hj,he⟩
    rw [← run_add]
    omega
  exact Nat.not_succ_le_self L hb.duration

end LangtonsAnt.AxialCurrent

