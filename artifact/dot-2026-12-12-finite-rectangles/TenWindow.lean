import TenRectangle
import WidthTenConjecture

/-!
A replayable, purely geometric witness of eventual standardness: a single
finite passage through a fresh strip of twelve levels. The width in the
longitudinal direction is fixed by the one-suffix replay budget. No
candidate period, drift, read word, or onset time appears in the witness.
-/
namespace LangtonsAnt.WidthTen
open DiagonalStrip

def WindowAt (s : State) (k : Nat) (X B : Int) (N : Nat) : Prop :=
  s.pos.1 < X ∧ (∀ p : Point, X ≤ p.1 → s.board p = false) ∧
  RectangleGuard s X (X+k+5) B (B+11) N ∧ X+k+5 ≤ (run s N).pos.1

def Window (s : State) (k : Nat) : Prop :=
  ∃ r X B N, WindowAt (rotateState r s) k X B N

private theorem flip_view (r : Direction) (s : State) :
    rotateState .south (rotateState r s) = rotateState (rotateDir .south r) s := by
  obtain ⟨b,p,d⟩ := s
  cases r <;> cases d <;> simp [rotateState, rotateDir, inverseRotation,
    rotatePoint, Direction.right, Direction.left]

theorem east_window {s : State} {B : Int} {T : Nat}
    (hf : FiniteSupport s.board)
    (hs : ∀ i, T ≤ i → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+10)
    (he : EscapesEast s) (k : Nat) (L : Int) :
    ∃ X N, L ≤ X ∧ WindowAt s k X B N := by
  obtain ⟨x,hw,hb⟩ := fresh_east_cut hf
  let X := max L (x+T+2)
  obtain ⟨N,hN⟩ := he (X+k+4)
  refine ⟨X,N,by dsimp [X]; omega,by dsimp [X]; omega,
    fun p hp => hb p (by dsimp [X] at hp; omega),?_,by have := hN N (Nat.le_refl _); omega⟩
  intro i _ hx _
  have hi : T ≤ i := by
    have := crossing_displacement s i
    dsimp [X] at hx
    omega
  have := hs i hi
  omega

/-- Standard tails admit witnesses arbitrarily far beyond the original
board. The converse will use a single witness, not a sequence of them. -/
theorem standard_windows {s : State} (hf : FiniteSupport s.board) (hs : EventuallyStandard s)
    (k : Nat) (L : Int) : ∃ r X B N, L ≤ X ∧ WindowAt (rotateState r s) k X B N := by
  obtain ⟨r,B,T,h⟩ := standard_captured_ten hs
  rcases strip_tail_escapes_one_end (rotateState r s) B 10 T h with he | hw
  · obtain ⟨X,N,hx,hi⟩ := east_window (finiteSupport_rotate hf r) h he k L
    exact ⟨r,X,B,N,hx,hi⟩
  · have h' (i : Nat) (hi : T ≤ i) :
        -B-10 ≤ weight (run (rotateState .south (rotateState r s)) i).pos ∧
        weight (run (rotateState .south (rotateState r s)) i).pos ≤ -B-10+10 := by
      rw [rotate_run]
      have := h i hi
      change -B-10 ≤ weight (rotatePoint .south (run (rotateState r s) i).pos) ∧
        weight (rotatePoint .south (run (rotateState r s) i).pos) ≤ -B-10+10
      simp only [rotatePoint,weight] at this ⊢
      omega
    have he : EscapesEast (rotateState .south (rotateState r s)) := by
      intro x
      obtain ⟨N,hN⟩ := hw (-x)
      refine ⟨N,fun i hi => ?_⟩
      rw [rotate_run]
      change x < -(run (rotateState r s) i).pos.1
      have := hN i hi
      omega
    obtain ⟨X,N,hx,hi⟩ := east_window (finiteSupport_rotate (finiteSupport_rotate hf r) .south) h' he k L
    rw [flip_view] at hi
    exact ⟨_,X,-B-10,N,hx,hi⟩

theorem standard_of_window {D : Row → Prop} {k : Nat} {s : State}
    (hr : Roster D) (hu : TimedRight D k) (hw : Window s k) : EventuallyStandard s := by
  obtain ⟨r,X,B,N,hx,hb,hg,he⟩ := hw
  obtain ⟨T,hT⟩ := rectangle_eleven_standard hr hu hx (fun p hp _ _ => hb p hp) hg he
  have h := hT.rotate (inverseRotation r)
  rw [rotateState_inverse] at h
  exact ⟨T,_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],h⟩

theorem standard_iff_window {D : Row → Prop} {k : Nat} {s : State}
    (hr : Roster D) (hu : TimedRight D k) (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Window s k := by
  refine ⟨fun hs => ?_,standard_of_window hr hu⟩
  obtain ⟨r,X,B,N,_,h⟩ := standard_windows hf hs k 0
  exact ⟨r,X,B,N,h⟩

theorem conjecture_iff_windows {D : Row → Prop} {k : Nat}
    (hr : Roster D) (hu : TimedRight D k) :
    HighwayConjecture ↔ ∀ s : State, FiniteSupport s.board → Window s k :=
  ⟨fun h s hf => (standard_iff_window hr hu hf).mp (h s hf),
    fun h s hf => standard_of_window hr hu (h s hf)⟩

private def gate (X Y B : Int) (p : Point) : Bool :=
  decide (X-1 ≤ p.1 → p.1 ≤ Y → B ≤ weight p ∧ weight p ≤ B+11)

/-- One forward pass, using the existing finite step interpreter. Positions,
not colors or directions, are inspected after rotation. -/
def scanWindow (r : Direction) (X Y B : Int) : Nat → FiniteState → Bool
  | 0, s => gate X Y B (rotatePoint r s.pos) && decide (Y ≤ (rotatePoint r s.pos).1)
  | n+1, s => gate X Y B (rotatePoint r s.pos) && scanWindow r X Y B n s.step

private theorem rectangle_succ {s : State} {X Y B H : Int} {N : Nat} :
    RectangleGuard s X Y B H (N+1) ↔
      (X-1 ≤ s.pos.1 → s.pos.1 ≤ Y → B ≤ weight s.pos ∧ weight s.pos ≤ H) ∧
      RectangleGuard (step s) X Y B H N := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    rw [show step s = run s 1 by rfl,←run_add]
    exact h (1+j) (by omega)
  · rintro ⟨h,h'⟩ j hj
    cases j with
    | zero => exact h
    | succ j =>
      rw [show j+1=1+j by omega,run_add]
      exact h' j (by omega)

theorem scanWindow_exact (r : Direction) (X Y B : Int) (N : Nat) (s : FiniteState) :
    scanWindow r X Y B N s = true ↔
      RectangleGuard (rotateState r s.toState) X Y B (B+11) N ∧
      Y ≤ (run (rotateState r s.toState) N).pos.1 := by
  induction N generalizing s with
  | zero =>
    simp only [scanWindow,gate,Bool.and_eq_true,decide_eq_true_eq,RectangleGuard,
      Nat.le_zero,forall_eq,run_zero]
    rfl
  | succ N ih =>
    rw [scanWindow,Bool.and_eq_true,ih,FiniteState.toState_step,←rotate_step,
      rectangle_succ,show N+1=1+N by omega,run_add]
    simp only [gate,decide_eq_true_eq,and_assoc]
    rfl

def windowCheck (s : FiniteState) (r : Direction) (k : Nat) (X B : Int) (N : Nat) : Bool :=
  decide ((rotatePoint r s.pos).1 < X) &&
    s.black.all (fun p => decide ((rotatePoint r p).1 < X)) &&
    scanWindow r X (X+k+5) B N s

private theorem clear_at_rotation (s : FiniteState) (r : Direction) (X : Int) :
    (∀ p ∈ s.black, (rotatePoint r p).1 < X) ↔
    ∀ p : Point, X ≤ p.1 → (rotateState r s.toState).board p = false := by
  constructor
  · intro h p hp
    change decide (rotatePoint (inverseRotation r) p ∈ s.black) = false
    apply decide_eq_false
    intro hem
    have hh := h _ hem
    rw [inverse_rotatePoint] at hh
    omega
  · intro h p hp
    by_cases hx : X ≤ (rotatePoint r p).1
    · have ha := h _ hx
      simp [rotateState,FiniteState.toState,hp] at ha
    · omega

theorem windowCheck_exact (s : FiniteState) (r : Direction) (k : Nat) (X B : Int) (N : Nat) :
    windowCheck s r k X B N = true ↔ WindowAt (rotateState r s.toState) k X B N := by
  simp only [windowCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    clear_at_rotation,scanWindow_exact,and_assoc,WindowAt]
  rfl

theorem standard_iff_windowCheck {D : Row → Prop} {k : Nat} (hr : Roster D)
    (hu : TimedRight D k) (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ r X B N, windowCheck s r k X B N = true := by
  rw [standard_iff_window hr hu s.finiteSupport]
  simp only [windowCheck_exact,Window]

#print axioms standard_iff_window
#print axioms conjecture_iff_windows
#print axioms windowCheck_exact
#print axioms standard_iff_windowCheck

end LangtonsAnt.WidthTen
