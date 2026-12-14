import FrameGuard

/-!
# A finite positive certificate from just the outer frame

No terminal pose, list order, time or initial diagram is supplied to
the boolean test. Positive soundness is for genuine displayed frames
of a later state, when the earlier data fit in a half-radius box.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette BoardTrace
set_option maxHeartbeats 0
variable {s t : FiniteState} {u : State} {ps : List Point} {n : Nat}

def Gap (ps : List Point) : Prop :=
  ((extent ps/2 : Nat):Int)≤gate ps-6 ∧ ((extent ps/2 : Nat):Int)≤depth ps-18

instance (ps : List Point) : Decidable (Gap ps) := by unfold Gap;infer_instance

def both (ps : List Point) (m : Point) : Bool :=
  grade ps (orient 0 m).1 && grade ps (orient 1 m).1

def sight (ps : List Point) : Bool :=
  decide (Gap ps) &&
    match probe (east ps) ps,probe (south ps) (ps.map (rotatePoint .west)) with
    | some x,some y => both ps (x,-y)
    | _,_ => false

def seek (ps : List Point) : Bool :=
  [Direction.north,.east,.south,.west].any fun r =>
    sight (ps.map (rotatePoint r))

theorem seek_iff : seek ps=true ↔ ∃ r, sight (ps.map (rotatePoint r))=true := by
  unfold seek
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,_,h⟩;exact ⟨r,h⟩
  rintro ⟨r,h⟩
  exact ⟨r,by cases r <;> simp,h⟩

theorem Gap.ahead (g : Gap ps) (e : 2*radius s≤extent ps) : Ahead s ps := by
  unfold Gap at g
  unfold Ahead
  omega

theorem sight_iff (h : Corner t ps) (rel : run s.toState n=t.toState)
    (size : 2*radius s≤extent ps) :
    sight ps=true ↔ Gap ps ∧
      2*((east ps:Int)+1)≤(middle t.toState).1 ∧
      2*((south ps:Int)+1)≤ -(middle t.toState).2 ∧
      both ps (middle t.toState)=true := by
  unfold sight
  by_cases g : Gap ps
  · have a := (g.ahead size).ready
    rw [h.east_probe rel a.1,h.south_probe rel a.2]
    by_cases x : 2*((east ps:Int)+1)≤(middle t.toState).1
    · by_cases y : 2*((south ps:Int)+1)≤ -(middle t.toState).2
      · simp [g,x,y]
      simp [g,x,y]
    simp [g,x]
  simp [g]

theorem grade_of_both (a : both ps (middle t.toState)=true) : grade ps t.pos=true := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp a
  have e : axisParity t.toState=0 ∨ axisParity t.toState=1 := by unfold axisParity;omega
  have u : grade ps (orient (axisParity t.toState) (middle t.toState)).1=true := by
    rcases e with e|e
    · rw [e];exact h
    rw [e];exact k
  rw [orient_middle] at u
  exact u

theorem sight_sound (rule : RouteRule) (h : Corner t ps) (rel : run s.toState n=t.toState)
    (size : 2*radius s≤extent ps) (yes : sight ps=true) : EventuallyStandard s.toState := by
  obtain ⟨g,_,_,a⟩ := (sight_iff h rel size).mp yes
  exact from_test rule ⟨n,rel⟩ (h.test (g.ahead size) (grade_of_both a))

theorem seek_sound (rule : RouteRule) (h : Displays t.toState.board ps)
    (rel : run s.toState n=t.toState) (size : 2*radius s≤extent ps)
    (yes : seek ps=true) : EventuallyStandard s.toState := by
  obtain ⟨r,sight_r⟩ := seek_iff.mp yes
  have scaled : 2*radius (s.rotate r)≤extent (ps.map (rotatePoint r)) := by
    have e : extent (ps.map (rotatePoint r))=extent ps := extent_rotate r (proxy ps)
    rw [radius_rotate,e]
    exact size
  have std := sight_sound rule (h.corner r) (rotate_later rel r) scaled sight_r
  rw [FiniteState.toState_rotate] at std
  obtain ⟨T,v,hv,hh⟩ := std
  have back := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

def ShownLater (u : State) (ps : List Point) : Prop :=
  ∃ n, Displays (run u n).board ps

theorem positive (rule : RouteRule) (h : ShownLater u ps)
    (small : Fits u (extent ps)) (yes : seek ps=true) : EventuallyStandard u := by
  obtain ⟨f,rfl⟩ := finite_form (fits_finite small)
  obtain ⟨n,l⟩ := h
  rw [←f.toState_run] at l
  exact seek_sound rule l (f.toState_run n).symm (fits_iff.mp small) yes

#print axioms sight_iff
#print axioms sight_sound
#print axioms seek_sound
#print axioms positive
end LangtonsAnt.Pigment.Frame
