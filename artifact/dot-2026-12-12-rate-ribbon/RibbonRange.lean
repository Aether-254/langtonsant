import RibbonFrame

/-!
# Distances between consecutive perpendicular pairs

For an A pair (gap 14), at its first landing the other edge is
1,3,…,17 steps away. At the following B first landing (gap 10)
the corresponding distance is 0,2,…,16.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {j : Nat} {z : Bool}

def depth (s : State) (j : Nat) (z : Bool) := (chart s j z).v (run s j).pos

def InRange (z : Bool) (d : Int) : Prop :=
  0≤d ∧ d≤(if z then 17 else 16) ∧ d%2=(if z then 1 else 0)

theorem Bridge.next_depth (h : Bridge s j z) :
    depth s (j+duration z) (!z)=(chart s j z).u (run s (j+duration z)).pos := by
  rw [depth,h.transpose,Chart.next_uv _ _ |>.2]

theorem Bridge.first_depth (h : Bridge s j true) : InRange true (depth s j true) := by
  have hp : (run s (j+47)).dir.horizontal≠(run s j).dir.horizontal := by
    simpa only [Chart.perp,chart,duration,ite_true] using perpendicular s j true
  have ht := travel (run s (j+47)).dir (run s j) 47
  rw [←run_add,stride,ite_eq_right hp] at ht
  have hu := travel (run s (j+47)).dir (run s (j+14)) 33
  have hd : (run s (j+14)).dir=(run s j).dir := h.left.first.facing
  rw [←run_add,show j+14+33=j+47 by omega,stride,hd,ite_eq_right hp] at hu
  have hz := transverse_unit hp h.left.transverse
  have hx := h.before (i:=0) (by decide)
  change 0≤depth s j true at hx
  have hl : depth s j true=along (run s (j+47)).dir (run s (j+47)).pos-1-
      along (run s (j+47)).dir (run s j).pos := by
    simp only [depth,chart,Chart.v,duration,ite_true]
  change 0≤depth s j true ∧ depth s j true≤17 ∧ depth s j true%2=1
  rw [show gap true=14 from rfl] at hz
  unfold Reach at ht hu
  omega

theorem Bridge.second_depth (h : Bridge s j true) :
    InRange false (depth s (j+47) false) := by
  have ht := travel (run s j).dir (run s (j+14)) 33
  have hd : (run s (j+14)).dir=(run s j).dir := h.left.first.facing
  rw [←run_add,show j+14+33=j+47 by omega,stride,hd,ite_eq_left rfl] at ht
  have hx := h.ceiling (i:=47) (by decide)
  have hu := h.left.first.next
  rw [show gap true=14 from rfl] at hu
  have he : depth s (j+47) false=(chart s j true).u (run s (j+47)).pos := h.next_depth
  rw [he]
  change 0≤(chart s j true).u (run s (j+47)).pos at hx
  simp only [InRange,Chart.u,chart,Bool.false_eq_true,ite_false] at hx ⊢
  unfold Reach at ht
  omega

theorem Bridge.small_u (h : Bridge s j z) {i : Nat} (hi : i≤duration z) :
    (chart s j z).u (run s (j+i)).pos≤30 := by
  have ht := travel (run s j).dir (run s j) i
  rw [←run_add,stride,ite_eq_left rfl] at ht
  have hm : duration z≤57 := by cases z <;> decide
  simp only [chart,Chart.u]
  unfold Reach at ht
  omega

theorem small_v (hr : InRange z (depth s j z)) {i : Nat} (hi : i≤duration z) :
    (chart s j z).v (run s (j+i)).pos≤46 := by
  have ht := travel (run s (j+duration z)).dir (run s j) i
  have hp : (run s (j+duration z)).dir.horizontal≠(run s j).dir.horizontal := perpendicular s j z
  rw [←run_add,stride,ite_eq_right hp] at ht
  have hm : duration z≤57 := by cases z <;> decide
  have hb : depth s j z≤17 := Int.le_trans hr.2.1 (by split <;> decide)
  simp only [depth,chart,Chart.v] at hb ⊢
  unfold Reach at ht
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.first_depth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.second_depth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.small_u
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.small_v
