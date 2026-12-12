import LowWall

/-!
# Four marks and opposite diagonal blockers force a rectangle

Each of the two distant columns, and each of the two distant rows,
must carry at least two marks. Under a cap of four this leaves only
the four corner positions. The angular separation used here is proved
for the forward and backward blank comparison paths.
-/
namespace LangtonsAnt.LowBlack
open BoardTrace TimeReversal

def Across (R : Nat) (x y : Int) : Prop :=
  ((R : Int) < x ∧ y < -(R : Int)) ∨ ((R : Int) < y ∧ x < -(R : Int))

def Opposed (R : Nat) (p q : Point) : Prop := Across R p.1 q.1 ∧ Across R p.2 q.2

theorem Opposed.inside {R : Nat} {p q z : Point} (h : Opposed R p q)
    (hx : z.1.natAbs ≤ R) (hy : z.2.natAbs ≤ R) : Box p q z := by
  simp only [Opposed,Across,Box,AxisBox] at h ⊢
  omega

theorem Opposed.symm {R : Nat} {p q : Point} (h : Opposed R p q) : Opposed R q p := by
  simp only [Opposed,Across] at h ⊢
  omega

theorem Opposed.line {R : Nat} {p q : Point} (h : Opposed R p q) (b : Bool) :
    Across R (coord b p) (coord b q) := by
  cases b
  · exact h.1
  · exact h.2

theorem blank_opposed (p : Point) (d : Direction) (R : Nat) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J, Opposed R (run (whiteAt p d) i).pos
      (run (back (whiteAt p d)) j).pos := by
  let v := rotatePoint d (-2,-2)
  have hv : DiagonalDrift v := diagonal_rotated_southwest d
  have he : rotatePoint (oppositeC d) (-2,-2) = negPoint v := by cases d <;> rfl
  have hw : DiagonalDrift (negPoint v) := by
    simp only [negPoint,DiagonalDrift] at hv ⊢;omega
  have hs := (whiteAt_standard (move p (oppositeC d)) (oppositeC d)).1
  rw [he] at hs
  have hb : Advances (back (whiteAt p d)) (negPoint v) := advances hs hw
  have ha : Advances (whiteAt p d) v := advances (whiteAt_standard p d).1 hv
  obtain ⟨T,hT⟩ := ha R
  obtain ⟨U,hU⟩ := hb R
  refine ⟨T+U,fun i hi j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := hT i (by omega)
  obtain ⟨h₃,h₄⟩ := hU j (by omega)
  simp only [negPoint,along] at h₁ h₂ h₃ h₄
  unfold DiagonalDrift at hv
  unfold Opposed Across
  rcases hv with ⟨hx|hx,hy|hy⟩ <;> simp [hx,hy] at h₁ h₂ h₃ h₄ <;> omega

namespace Cluster
variable {s : State} {c : Cluster s 4} {n R B : Nat} {p q z : Point}

theorem Fence.two_lines (h : c.Fence R) (hr : R ≤ B) (hn : c.sel n)
    (b : Bool) (ho : Across B (coord b p) (coord b q))
    (hp : (run s n).board p = true) (hq : (run s n).board q = true)
    (hz : (run s n).board z = true) :
    coord b z = coord b p ∨ coord b z = coord b q := by
  unfold Across at ho
  obtain ⟨a,ha,hap,ha'⟩ := h.partner n hn b p (by omega) hp
  obtain ⟨d,hd,hdq,hd'⟩ := h.partner n hn b q (by omega) hq
  apply Classical.byContradiction
  intro he
  have h₁ : a ≠ d := fun h => by have := congrArg (coord b) h;omega
  have h₂ : a ≠ q := fun h => by have := congrArg (coord b) h;omega
  have h₃ : p ≠ d := fun h => by have := congrArg (coord b) h;omega
  have h₄ : p ≠ q := fun h => by have := congrArg (coord b) h;omega
  have ha₁ : z ≠ a := fun h => by have := congrArg (coord b) h;omega
  have ha₂ : z ≠ p := fun h => by have := congrArg (coord b) h;omega
  have ha₃ : z ≠ d := fun h => by have := congrArg (coord b) h;omega
  have ha₄ : z ≠ q := fun h => by have := congrArg (coord b) h;omega
  have hu : [z,a,p,d,q].Nodup := by simp [ha₁,ha₂,ha₃,ha₄,ha,hd,h₁,h₂,h₃,h₄]
  have hl := c.size hn hu (by
    intro r hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact (by decide : ¬ 5 ≤ 4) hl

theorem Fence.corners (h : c.Fence R) (hr : R ≤ B) (hn : c.sel n) (ho : Opposed B p q)
    (hp : (run s n).board p = true) (hq : (run s n).board q = true)
    (hz : (run s n).board z = true) :
    (z.1 = p.1 ∨ z.1 = q.1) ∧ (z.2 = p.2 ∨ z.2 = q.2) :=
  ⟨h.two_lines hr hn false (ho.line false) hp hq hz,
   h.two_lines hr hn true (ho.line true) hp hq hz⟩

theorem Fence.box (h : c.Fence R) (hr : R ≤ B) (hn : c.sel n) (ho : Opposed B p q)
    (hp : (run s n).board p = true) (hq : (run s n).board q = true)
    (hz : (run s n).board z = true) : Box p q z := by
  have := h.corners hr hn ho hp hq hz
  unfold Box AxisBox
  omega

end Cluster
end LangtonsAnt.LowBlack
