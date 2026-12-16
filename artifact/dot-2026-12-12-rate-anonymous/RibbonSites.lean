import RibbonUnclocked

/-!
# The same cost for query positions alone
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

def sites (s : State) (N j : Nat) := (run s (N+j)).pos

private def course (p z : Point) : Direction :=
  if p.1<z.1 then .east else if z.1<p.1 then .west
  else if p.2<z.2 then .north else .south

private theorem course_move (p : Point) (d : Direction) :
    course p (move p d)=d := by
  cases d with
  | north => simp [course,move,show p.2<p.2+1 by omega]
  | south => simp [course,move,show ¬p.2<p.2-1 by omega]
  | west => simp [course,move,show ¬p.1<p.1-1 by omega,show p.1-1<p.1 by omega]
  | east => simp [course,move,show p.1<p.1+1 by omega]

private theorem incoming (s : State) (N i : Nat) :
    course (sites s N i) (sites s N (i+1))=(run s (N+(i+1))).dir := by
  rw [←Nat.add_assoc]
  change course (run s (N+i)).pos (move (run s (N+i)).pos (run s (N+i+1)).dir)=_
  exact course_move _ _

/-- At zero the incoming edge is not directly observed. Use the copy
104 steps later. At every positive time use its own incoming edge. -/
def enhance (z : Nat → Point) : Nat → Point × Direction
  | 0 => (z 0,course (z 103) (z 104))
  | i+1 => (z (i+1),course (z i) (z (i+1)))

theorem enhance_sites {s : State} {N U : Nat} {v : Point}
    (h : HighwayFrom s U 104 v) (hn : U≤N) :
    enhance (sites s N)=poses s N := by
  funext j
  cases j with
  | zero =>
    have hi := incoming s N 103
    rw [show 103+1=104 by decide] at hi
    rw [enhance,hi,(h N hn).2]
    rfl
  | succ i =>
    rw [enhance]
    exact Prod.ext rfl (incoming s N i)

theorem anonymous_sites (proof : Plans) (small : Bool) (K k : Nat) :
    Anonymous sites small K k ↔ 416≤k := by
  rw [←anonymous_poses proof small K k]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨fun f i => enhance (g f i),?_⟩
    intro s a b c d t N ht hs hh hn
    obtain ⟨i,hi⟩ := hg s a b c d t N ht hs hh hn
    have hx := stream proof hs hh hn
    exact ⟨i,(congrArg enhance hi).trans (enhance_sites hx.highway (Nat.sub_le _ _))⟩
  rintro ⟨g,hg⟩
  refine ⟨fun f i j => (g f i j).1,?_⟩
  intro s a b c d t N ht hs hh hn
  obtain ⟨i,hi⟩ := hg s a b c d t N ht hs hh hn
  exact ⟨i,congrArg (fun z j => (z j).1) hi⟩

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.enhance_sites
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.anonymous_sites
