import LowBlockers
import SingleFlipReduction

/-!
# Escaping cores and black-count deficits

If either time direction of a core eventually leaves every horizontal
and vertical strip, there must be at least three extra marks. If the two
directions eventually separate in both coordinates, at least four are
needed. The latter applies in particular to every blank core.
-/
namespace LangtonsAnt.LowBlack
open Cluster TimeReversal

def CornerEscape (u : State) : Prop :=
  ∀ R, ∃ T, ∀ i ≥ T, Outside R (run u i).pos

def Separate (u v : State) : Prop :=
  ∀ R, ∃ T, ∀ i ≥ T, ∀ j ≥ T, Outside R (run u i).pos ∧ Outside R (run v j).pos ∧
    (run u i).pos.1 ≠ (run v j).pos.1 ∧ (run u i).pos.2 ≠ (run v j).pos.2

theorem Cluster.corner_deficit {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : CornerEscape c.core ∨ CornerEscape (back c.core)) :
    c.marks.length + 3 ≤ k := by
  obtain ⟨R,hR⟩ := c.fenced hf
  rcases he with ha | hb
  · obtain ⟨J,hJ⟩ := ha R
    obtain ⟨U,hU⟩ := c.blockers hf J
    obtain ⟨n,hn,hs⟩ := c.often U
    obtain ⟨i,hi,_,_,_,hp,_⟩ := hU n hn hs
    exact hR.pay_corner hs (hJ i hi) hp c.unique (hR.core_away hs (hJ i hi))
  · obtain ⟨J,hJ⟩ := hb R
    obtain ⟨U,hU⟩ := c.blockers hf J
    obtain ⟨n,hn,hs⟩ := c.often U
    obtain ⟨_,_,j,hj,_,_,_,hp,_⟩ := hU n hn hs
    exact hR.pay_corner hs (hJ j hj) hp c.unique (hR.core_away hs (hJ j hj))

theorem Cluster.separate_deficit {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : Separate c.core (back c.core)) :
    c.marks.length + 4 ≤ k := by
  obtain ⟨R,hR⟩ := c.fenced hf
  obtain ⟨J,hJ⟩ := he R
  obtain ⟨U,hU⟩ := c.blockers hf J
  obtain ⟨n,hn,hs⟩ := c.often U
  obtain ⟨i,hi,j,hj,_,hp,_,hq,hq'⟩ := hU n hn hs
  obtain ⟨ho,_,hx,hy⟩ := hJ i hi j hj
  have hd := List.nodup_cons.mpr ⟨hq',c.unique⟩
  refine hR.pay_corner hs ho hp hd ?_
  intro q h
  rcases List.mem_cons.mp h with rfl | hm
  · exact ⟨hq,Ne.symm hx,Ne.symm hy⟩
  · exact hR.core_away hs ho _ hm

private theorem lower_list (xs : List Int) : ∃ B : Nat, ∀ x ∈ xs, -(B : Int) ≤ x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+x.natAbs,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · omega
    · have := hB z hm;omega

private theorem grows (f : Nat → Int) (T : Nat) (h : ∀ i ≥ T, f i < f (i+104)) (R : Nat) :
    ∃ J, ∀ i ≥ J, (R : Int) < f i := by
  obtain ⟨B,hB⟩ := lower_list ((List.range (T+104)).map f)
  have hb (i : Nat) : (i : Int) ≤ T+104+104*(f i+B) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < T+104
      · have := hB (f i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
        omega
      · have hs := h (i-104) (by omega)
        rw [show i-104+104=i by omega] at hs
        have := ih (i-104) (by omega)
        omega
  exact ⟨T+104+104*(B+R+1),fun i hi => by have := hb i;omega⟩

def along (d x : Int) : Int := if 0 < d then x else -x

def Advances (u : State) (v : Point) : Prop :=
  ∀ R : Nat, ∃ T, ∀ i ≥ T, (R : Int) < along v.1 (run u i).pos.1 ∧
    (R : Int) < along v.2 (run u i).pos.2

theorem advances {u : State} {T : Nat} {v : Point} (h : HighwayFrom u T 104 v)
    (hv : DiagonalDrift v) : Advances u v := by
  intro R
  have hstep (i : Nat) (hi : T ≤ i) := (h i hi).1
  obtain ⟨J,hJ⟩ := grows (fun i => along v.1 (run u i).pos.1) T (by
    intro i hi
    rw [hstep i hi]
    simp only [along]
    unfold DiagonalDrift at hv
    split <;> omega) R
  obtain ⟨K,hK⟩ := grows (fun i => along v.2 (run u i).pos.2) T (by
    intro i hi
    rw [hstep i hi]
    simp only [along]
    unfold DiagonalDrift at hv
    split <;> omega) R
  exact ⟨J+K,fun i hi => ⟨hJ i (by omega),hK i (by omega)⟩⟩

theorem Advances.corner {u : State} {v : Point} (h : Advances u v) : CornerEscape u := by
  intro R
  obtain ⟨J,hJ⟩ := h R
  refine ⟨J,fun i hi => ?_⟩
  obtain ⟨ha,hb⟩ := hJ i hi
  unfold along at ha hb
  unfold Outside
  split at ha <;> split at hb <;> omega

theorem standard_corner {u : State} (h : EventuallyStandard u) : CornerEscape u := by
  obtain ⟨T,v,hv,h⟩ := h
  exact (advances h.1 hv).corner

theorem opposite_separate {u w : State} {v : Point} (hv : DiagonalDrift v)
    (h : Advances u v) (h' : Advances w (negPoint v)) : Separate u w := by
  intro R
  obtain ⟨T,hT⟩ := h R
  obtain ⟨U,hU⟩ := h' R
  refine ⟨T+U,fun i hi j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := hT i (by omega)
  obtain ⟨h₃,h₄⟩ := hU j (by omega)
  simp only [negPoint,along] at h₁ h₂ h₃ h₄
  unfold DiagonalDrift at hv
  unfold Outside
  rcases hv with ⟨hx|hx,hy|hy⟩ <;> simp [hx,hy] at h₁ h₂ h₃ h₄ <;> omega

theorem blank_separate (p : Point) (d : Direction) : Separate (whiteAt p d) (back (whiteAt p d)) := by
  let v := rotatePoint d (-2,-2)
  have hv : DiagonalDrift v := by cases d <;> unfold DiagonalDrift <;> decide
  have hd : rotatePoint (oppositeC d) (-2,-2) = negPoint v := by cases d <;> rfl
  have hw : DiagonalDrift (negPoint v) := by
    simp only [negPoint,DiagonalDrift] at hv ⊢;omega
  have hs := (whiteAt_standard (move p (oppositeC d)) (oppositeC d)).1
  rw [hd] at hs
  exact opposite_separate hv (advances (whiteAt_standard p d).1 hv) (advances hs hw)

theorem Cluster.blank_deficit {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (h : c.marks = []) : 4 ≤ k := by
  have he : c.core = whiteAt c.pos c.dir := by simp [core,h,whiteAt]
  have hd := c.separate_deficit hf (by rw [he];exact blank_separate _ _)
  omega

end LangtonsAnt.LowBlack
