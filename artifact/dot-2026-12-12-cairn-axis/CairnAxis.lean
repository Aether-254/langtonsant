import CairnGap
import CairnShift

/-!
# Direct two-mark completion along any hypothetical two-cell axial tail

Only the position translation is needed. This is not an existence
assertion for an axial highway, nor an assertion that the unedited
trajectory is itself standard.
-/
namespace LangtonsAnt.Pigment.Cairn
open Palette Inlet
open Buoy (place)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {T P t u : Nat} {r : Direction} {p v : Point}

theorem cancel (a b c : Point) (e : addPoint a c=addPoint b c) : a=b := by
  simp only [addPoint,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

theorem Shift.previous (d : Shift s T P v) (a : 0<Bight.level r v)
    (b : (cutoff s T P:Int)+Bight.level r v<Bight.level r p) (z : Record s u r p) :
    ∃ t o, u=t+P ∧ p=addPoint o v ∧ Record s t r o := by
  have l : T+P<u := high (r:=r) (by rw [z.endAt];omega)
  obtain ⟨t,w⟩ := Nat.le.dest (by omega : P≤u)
  rw [Nat.add_comm] at w
  subst u
  have h : p=addPoint (run s t).pos v := by rw [←z.endAt,d t (by omega)]
  rw [h,level_add] at b
  refine ⟨t,(run s t).pos,rfl,h,rfl,?_,?_⟩
  · obtain ⟨j,x,y⟩ := z.last
    have k : j=t-1+P := by omega
    rw [k,d (t-1) (by omega),h,←commute] at y
    exact ⟨t-1,by omega,cancel _ _ _ y⟩
  intro i q
  by_cases m : i<T
  · have d' : Bight.level r (run s i).pos≤(cutoff s T P:Int) :=
      Int.le_of_not_gt (fun u => (by have w := high u;omega))
    omega
  have u := z.past (i+P) (by omega)
  rw [d.climb (by omega),h,level_add] at u
  omega

theorem east (r : Direction) : Bight.level r (rotatePoint r (2,0))=2 := by
  rw [Bight.level,rotatePoint_inverse];rfl

theorem Shift.axis_all (d : Shift f.toState T P (rotatePoint r (2,0)))
    (z : Record f.toState u r p)
    (l : (cutoff f.toState T P:Int)+2<Bight.level r p)
    (b : 2*(radius f:Int)+4<Bight.level r p) :
    ∃ t, u=t+P ∧ t+6≤u ∧ (run f.toState t).pos=place r p (-2,0) := by
  obtain ⟨t,o,h,q,x⟩ := d.previous (r:=r) (by rw [east];decide) (by rw [east];exact l) z
  have v : p=place r o (2,0) := q
  rw [v,Bight.shifted,show weight (2,0)=2 by rfl] at b
  rw [v] at z
  have g := gap x z (by omega) (by rw [Bight.shifted];rfl)
  exact ⟨t,h,g,by rw [v,side,x.endAt]⟩

theorem Shift.witnesses (d : Shift f.toState T P (rotatePoint r (2,0))) :
    Inlet.Frequent f.toState := by
  intro K
  obtain ⟨t,o,a,z,u⟩ := d.high_record (r:=r) (by rw [east];decide) (K+2*radius f+2)
  have q : (K:Int)<Bight.level r (place r o (2,0)) := by
    rw [Bight.shifted,show weight (2,0)=2 by rfl];omega
  exact ⟨t+P,r,place r o (2,0),q,u,pair z u (by omega)⟩

theorem Shift.direct (d : Shift f.toState T P (rotatePoint r (2,0))) : Quay.Direct f 2 :=
  d.witnesses.direct

def AxialTwo (v : Point) :=
  v=(2,0) ∨ v=(-2,0) ∨ v=(0,2) ∨ v=(0,-2)

theorem rotate (h : AxialTwo v) : ∃ r, v=rotatePoint r (2,0) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨.north,rfl⟩
  · exact ⟨.south,rfl⟩
  · exact ⟨.west,rfl⟩
  exact ⟨.east,rfl⟩

theorem axis (_positive : 0<P) (v2 : AxialTwo v)
    (h : HighwayFrom f.toState T P v) : Quay.Direct f 2 := by
  obtain ⟨r,rfl⟩ := rotate v2
  exact Shift.direct (T:=T) (P:=P) (r:=r) (fun i l => (h i l).1)

theorem axis_crest (positive : 0<P) (v2 : AxialTwo v)
    (h : HighwayFrom f.toState T P v) (a : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+2 :=
  (axis positive v2 h).bound a

#print axioms Shift.previous
#print axioms Shift.axis_all
#print axioms Shift.witnesses
#print axioms Shift.direct
#print axioms rotate
#print axioms axis
#print axioms axis_crest
end LangtonsAnt.Pigment.Cairn
