import PlaneSight
import PlaneData

/-!
# Eight common witnesses for every integer supporting normal

The list of at most eight distinct query indices is selected before
the normal. For all nonzero integer normals, the displacement takes
both strictly positive and strictly negative values on this one list.
-/
namespace LangtonsAnt.Pigment.Plane
open Dock
set_option maxHeartbeats 760000
variable {s : State} {ps : List Point} {ns : List Nat}

theorem checked : ∀ g∈events, verified g 253 2 := by
  intro g e
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact testWest
  · exact testEast
  · exact testLow
  · exact testHigh
  · exact testSw
  · exact testNw
  · exact testSe
  exact testNe

theorem common (h : Covers s 253 ps) (l : ps.length≤2) :
    ∃ js : List Nat, js.length=8 ∧ (∀ i∈js, i≤253) ∧ Seen s js :=
  gather checked h l

theorem dot_rotate (r : Direction) (a b : Point) :
    dot (rotatePoint r a) (rotatePoint r b)=dot a b := by
  cases r <;> simp [dot,rotatePoint,Int.neg_mul,Int.mul_neg,Int.add_comm]

theorem Seen.below (e : Seen s ns) (d : Point) (z : d≠(0,0)) :
    ∃ i∈ns, dot d (displacement s i)<0 := by
  let r := eastify s.dir
  have u : (rotatePoint r d).1≠0 ∨ (rotatePoint r d).2≠0 := by
    by_cases x : (rotatePoint r d).1=0
    · right
      intro y
      have t : rotatePoint r d=(0,0) := Prod.ext x y
      have k := congrArg (rotatePoint (inverseRotation r)) t
      rw [rotatePoint_inverse] at k
      exact z (k.trans (by cases inverseRotation r <;> rfl))
    exact .inl x
  obtain ⟨i,h,t⟩ := e.negative _ _ u
  refine ⟨i,h,?_⟩
  rw [←dot_rotate r]
  exact t

def Straddles (s : State) (ns : List Nat) :=
  ∀ d : Point, d≠(0,0) →
    (∃ i∈ns, dot d (displacement s i)<0) ∧
    (∃ j∈ns, 0<dot d (displacement s j))

theorem Seen.straddles (e : Seen s ns) : Straddles s ns := by
  intro d z
  refine ⟨e.below d z,?_⟩
  have a : negPoint d≠(0,0) := by
    intro q
    apply z
    simp only [negPoint,Prod.mk.injEq] at q
    apply Prod.ext <;> simp only <;> omega
  obtain ⟨i,h,t⟩ := e.below _ a
  refine ⟨i,h,?_⟩
  simp only [dot,negPoint,Int.neg_mul] at t ⊢
  omega

theorem ring (h : Covers s 253 ps) (l : ps.length≤2) :
    ∃ js : List Nat, js.length=8 ∧ (∀ i∈js, i≤253) ∧ Straddles s js := by
  obtain ⟨js,a,b,e⟩ := common h l
  exact ⟨js,a,b,e.straddles⟩

theorem obstruction (d : Point) (n : d≠(0,0))
    (a : ∀ k≤253, 0≤dot d (displacement s k)) (h : Covers s 253 ps) :
    3≤ps.length := by
  by_cases p : 3≤ps.length
  · exact p
  obtain ⟨_,_,l,r⟩ := ring h (by omega)
  obtain ⟨k,b,t⟩ := (r d n).1
  exact False.elim (Int.not_lt_of_ge (a k (l k b)) t)

#print axioms checked
#print axioms common
#print axioms Seen.below
#print axioms Seen.straddles
#print axioms ring
#print axioms obstruction
end LangtonsAnt.Pigment.Plane
