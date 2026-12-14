import PigmentProbe
import PigmentCapacity
import PaletteWatch
import BoardTraceDecode

/-!
# Bare-board flag

The input is just a list of black points, possibly with duplicates.
No head location, heading, initial state or elapsed time is used by
the algorithm. The two possible orientations of a remote incoming
edge are tested, and both must pass in the same rotation.
-/
namespace LangtonsAnt.Pigment
open Palette BoardTrace
set_option maxHeartbeats 0

variable {s t : FiniteState} {n : Nat}

def candidate (xs : List Point) (m : Point) (a : Int) : FiniteState :=
  ⟨xs,(orient a m).1,.north⟩

def corners (xs : List Point) (m : Point) : Bool :=
  signal (candidate xs m 0) && signal (candidate xs m 1)

def lookout (xs : List Point) : Bool :=
  let r := extent xs / 2
  match probe r xs,probe r (xs.map (rotatePoint .west)) with
  | some u,some v => corners xs (u,-v)
  | _,_ => false

def flag (xs : List Point) : Bool :=
  [Direction.north,.east,.south,.west].any fun r =>
    lookout (xs.map (rotatePoint r))

theorem flag_iff {t : FiniteState} :
    flag t.black=true ↔ ∃ r : Direction, lookout (t.rotate r).black=true := by
  unfold flag
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,_,h⟩;exact ⟨r,h⟩
  rintro ⟨r,h⟩
  exact ⟨r,by cases r <;> simp,h⟩

theorem rotate_later (rel : run s.toState n=t.toState) (r : Direction) :
    run (s.rotate r).toState n=(t.rotate r).toState := by
  rw [FiniteState.toState_rotate,FiniteState.toState_rotate,rotate_run,rel]

theorem midpoint_west (t : FiniteState) :
    (middle (t.rotate .west).toState).1= -(middle t.toState).2 := by
  rw [FiniteState.toState_rotate]
  cases hd : t.toState.dir <;>
    simp [middle,rotateState,rotatePoint,rotateDir,Direction.left,hd,move] <;> omega

def Remote (t : FiniteState) : Prop :=
  2*((extent t.black/2 : Nat)+1 : Int)≤(middle t.toState).1 ∧
  2*((extent t.black/2 : Nat)+1 : Int)≤ -(middle t.toState).2

theorem lookout_iff (rel : run s.toState n=t.toState)
    (large : 2*radius s≤extent t.black) :
    lookout t.black=true ↔ Remote t ∧ corners t.black (middle t.toState)=true := by
  let r := extent t.black/2
  have a := probe_eq rel (show radius s≤r from by unfold r;omega)
  have b := probe_eq (rotate_later rel .west)
    (show radius (s.rotate .west)≤r from by rw [radius_rotate];unfold r;omega)
  rw [midpoint_west] at b
  change probe r (t.black.map (rotatePoint .west))=_ at b
  unfold lookout Remote
  unfold r at a b
  simp only [a,b]
  by_cases h : 2*((extent t.black/2 : Nat)+1 : Int)≤(middle t.toState).1
  · by_cases k : 2*((extent t.black/2 : Nat)+1 : Int)≤ -(middle t.toState).2
    · rw [ite_eq_left h,ite_eq_left k]
      simp only [Int.neg_neg,h,k,true_and]
    rw [ite_eq_left h,ite_eq_right k]
    simp only [h,k,true_and,false_and,Bool.false_eq_true]
  rw [ite_eq_right h]
  simp only [h,false_and,Bool.false_eq_true]

private theorem corner_pass {t : FiniteState} (h : corners t.black (middle t.toState)=true) :
    signal t=true := by
  have hh := Bool.and_eq_true_iff.mp h
  have e : axisParity t.toState=0 ∨ axisParity t.toState=1 := by unfold axisParity;omega
  have hc : signal (candidate t.black (middle t.toState) (axisParity t.toState))=true := by
    rcases e with e|e
    · rw [e];exact hh.1
    rw [e];exact hh.2
  unfold candidate at hc
  rw [orient_middle] at hc
  exact hc

theorem flag_sound (rule : RouteRule) (later : ∃ n, run s.toState n=t.toState)
    (large : 2*radius s≤extent t.black) (h : flag t.black=true) :
    EventuallyStandard s.toState := by
  obtain ⟨n,hn⟩ := later
  obtain ⟨r,k⟩ := flag_iff.mp h
  have bound : 2*radius (s.rotate r)≤extent (t.rotate r).black := by
    rw [radius_rotate,extent_rotate]
    exact large
  have g := (lookout_iff (rotate_later hn r) bound).mp k
  exact watch_sound rule ⟨n,hn⟩ (Nat.le_trans large (extent_le t))
    (watch_iff.mpr ⟨r,corner_pass g.2⟩)

theorem candidate_close (t : FiniteState) (a : Int) :
    let u := candidate t.black (middle t.toState) a
    t.pos.1-1≤u.pos.1 ∧ u.pos.1≤t.pos.1+1 ∧
    weight t.pos-1≤weight u.pos ∧ weight u.pos≤weight t.pos+1 := by
  cases hd : t.dir <;>
    simp [candidate,orient,middle,weight,FiniteState.toState,hd,move] <;>
    split <;> simp only <;> omega

#print axioms lookout_iff
#print axioms flag_sound
#print axioms candidate_close
end LangtonsAnt.Pigment
