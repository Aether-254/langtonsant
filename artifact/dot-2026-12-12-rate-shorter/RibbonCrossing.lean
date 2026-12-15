import RibbonSlice

/-!
# A last bridge with only a partial right-hand window

No follow-up link on the right is required to control the
transposition, either side of the physical flight, or the terminal
depth. This allows us to stop at the next perpendicular mark.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

structure Crossing (s : State) (j : Nat) (z : Bool) : Prop where
  left : Window s j z
  right : Opening s (j+duration z) (!z)

structure ThinArc (s : State) (j : Nat) (z : Bool) : Prop extends Crossing s j z where
  stop : InRange (!z) ((chart s j z).u (run s (j+duration z)).pos)

variable {s : State} {j : Nat} {z : Bool}

theorem Crossing.transpose (h : Crossing s j z) :
    chart s (j+duration z) (!z)=(chart s j z).next := by
  have ht : j+duration z+duration (!z)=j+104 := by cases z <;> rfl
  obtain ⟨hd,hx⟩ := h.left.shift
  simp only [chart,Chart.next,ht,hd,hx]
  rw [Chart.mk.injEq]
  exact ⟨rfl,rfl,by omega,by omega⟩

theorem Crossing.clear (h : Crossing s j z) (p : Point)
    (hp : (chart s j z).u p≤1 ∨ (chart s j z).v p<0) :
    (run s j).board p=false := by
  simp only [chart,Chart.u,Chart.v] at hp
  rcases hp with hu|hv
  · exact h.left.first.clear j (by omega) p (by omega)
  exact h.right.first.clear j (by omega) p (by omega)

theorem Crossing.before (h : Crossing s j z) {i : Nat} (hi : i<duration z) :
    0≤(chart s j z).v (run s (j+i)).pos := by
  have hh := h.right.first.past (j+i) (by omega)
  simp only [chart,Chart.v]
  omega

theorem Crossing.ceiling (h : Crossing s j z) {i : Nat} (hi : i≤duration z) :
    (if i<gap z then 1 else 0)≤(chart s j z).u (run s (j+i)).pos := by
  simp only [chart,Chart.u]
  split
  next he =>
    have := h.left.first.bound i he
    omega
  next he =>
    have hz : duration z<104 ∧ gap z<104 := by cases z <;> decide
    have hb := h.left.follow.bound (i-gap z) (by omega)
    rw [h.left.first.facing,show j+gap z+(i-gap z)=j+i by omega] at hb
    have := h.left.first.next
    omega

theorem Crossing.next_depth (h : Crossing s j z) :
    depth s (j+duration z) (!z)=(chart s j z).u (run s (j+duration z)).pos := by
  rw [depth,h.transpose,Chart.next_uv _ _ |>.2]

theorem Crossing.small_u (h : Crossing s j z) {i : Nat} (hi : i≤duration z) :
    (chart s j z).u (run s (j+i)).pos≤30 := by
  have ht := travel (run s j).dir (run s j) i
  rw [←run_add,stride,ite_eq_left rfl] at ht
  have hm : duration z≤57 := by cases z <;> decide
  simp only [chart,Chart.u]
  unfold Reach at ht
  omega

theorem Opening.depth_of_nonneg (h : Opening s j true) (hx : 0≤depth s j true) :
    InRange true (depth s j true) := by
  have hp : (run s (j+47)).dir.horizontal≠(run s j).dir.horizontal := by
    simpa only [Chart.perp,chart,duration,ite_true] using perpendicular s j true
  have ht := travel (run s (j+47)).dir (run s j) 47
  rw [←run_add,stride,ite_eq_right hp] at ht
  have hu := travel (run s (j+47)).dir (run s (j+14)) 33
  have hd : (run s (j+14)).dir=(run s j).dir := h.first.facing
  rw [←run_add,show j+14+33=j+47 by omega,stride,hd,ite_eq_right hp] at hu
  have hz := transverse_unit hp h.transverse
  have hl : depth s j true=along (run s (j+47)).dir (run s (j+47)).pos-1-
      along (run s (j+47)).dir (run s j).pos := by
    simp only [depth,chart,Chart.v,duration,ite_true]
  change 0≤depth s j true ∧ depth s j true≤17 ∧ depth s j true%2=1
  rw [show gap true=14 from rfl] at hz
  unfold Reach at ht hu
  omega

theorem Crossing.end_depth (h : Crossing s j false) :
    InRange true ((chart s j false).u (run s (j+57)).pos) := by
  rw [←show depth s (j+57) true=(chart s j false).u (run s (j+57)).pos from h.next_depth]
  apply h.right.depth_of_nonneg
  rw [←Bool.not_false,h.next_depth]
  exact h.ceiling (i:=57) (by decide)

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.transpose
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.clear
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.before
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.ceiling
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.next_depth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.small_u
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Opening.depth_of_nonneg
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Crossing.end_depth
