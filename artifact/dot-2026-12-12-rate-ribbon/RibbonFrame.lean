import RibbonStride

/-!
# At a change of leading axis the chart simply transposes

For the current outward heading d and the next outward heading e,
the coordinates of p are u=X−along d p, v=Y−along e p. At the
current first arrival u=1; at the next one v=−1.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

structure Chart where
  d : Direction
  e : Direction
  X : Int
  Y : Int

namespace Chart

def perp (f : Chart) : Prop := f.e.horizontal≠f.d.horizontal

def positive (f : Chart) := decide (f.e=f.d.left)

def u (f : Chart) (p : Point) := f.X-along f.d p
def v (f : Chart) (p : Point) := f.Y-along f.e p

def next (f : Chart) : Chart := ⟨f.e,f.d,f.Y+2,f.X⟩

theorem next_perp {f : Chart} (h : f.perp) : f.next.perp := Ne.symm h

theorem next_positive {f : Chart} (h : f.perp) : f.next.positive= !f.positive := by
  obtain ⟨d,e,_,_⟩ := f
  cases d <;> cases e <;> first | rfl | exact False.elim (h rfl)

theorem next_uv (f : Chart) (p : Point) : f.next.u p=f.v p+2 ∧ f.next.v p=f.u p := by
  simp only [u,v,next,and_true]
  omega

end Chart

def chart (s : State) (j : Nat) (z : Bool) : Chart :=
  let a := run s j
  let b := run s (j+duration z)
  ⟨a.dir,b.dir,along a.dir a.pos+1,along b.dir b.pos-1⟩

structure Bridge (s : State) (j : Nat) (z : Bool) : Prop where
  left : Window s j z
  right : Window s (j+duration z) (!z)

variable {s : State} {j : Nat} {z : Bool}

theorem perpendicular (s : State) (j : Nat) (z : Bool) : (chart s j z).perp := by
  change (run s (j+duration z)).dir.horizontal≠(run s j).dir.horizontal
  rw [run_add,axis,ite_eq_right (show ¬duration z%2=0 by cases z <;> decide)]
  cases (run s j).dir.horizontal <;> decide

theorem Bridge.transpose (h : Bridge s j z) :
    chart s (j+duration z) (!z)=(chart s j z).next := by
  have ht : j+duration z+duration (!z)=j+104 := by cases z <;> rfl
  obtain ⟨hd,hx⟩ := h.left.shift
  simp only [chart,Chart.next,ht,hd,hx]
  rw [Chart.mk.injEq]
  exact ⟨rfl,rfl,by omega,by omega⟩

theorem begin_u (s : State) (j : Nat) (z : Bool) :
    (chart s j z).u (run s j).pos=1 := by
  simp only [Chart.u,chart]
  omega

theorem end_v (s : State) (j : Nat) (z : Bool) :
    (chart s j z).v (run s (j+duration z)).pos= -1 := by
  simp only [Chart.v,chart]
  omega

theorem Bridge.clear (h : Bridge s j z) (p : Point)
    (hp : (chart s j z).u p≤1 ∨ (chart s j z).v p<0) :
    (run s j).board p=false := by
  simp only [chart,Chart.u,Chart.v] at hp
  rcases hp with hu|hv
  · exact h.left.first.clear j (by omega) p (by omega)
  exact h.right.first.clear j (by omega) p (by omega)

theorem Bridge.before (h : Bridge s j z) {i : Nat} (hi : i<duration z) :
    0≤(chart s j z).v (run s (j+i)).pos := by
  have hh := h.right.first.past (j+i) (by omega)
  simp only [chart,Chart.v]
  omega

theorem Bridge.ceiling (h : Bridge s j z) {i : Nat} (hi : i≤duration z) :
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

theorem Bridge.second (h : Bridge s j z) :
    (chart s j z).u (run s (j+gap z)).pos=0 := by
  simp only [chart,Chart.u,h.left.first.next,Int.sub_self]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.transpose
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.clear
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.before
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bridge.ceiling
