import TenWindow

/-!
One deterministic time-indexed geometry test. The board is simulated once;
all four orientations and twelve possible endpoint offsets then use this
same trace. No cut, witness word or period is supplied by the caller.
-/
namespace LangtonsAnt.WidthTen
open DiagonalStrip

/-- Reverse chronological trace, and last observation. -/
def observeWindow : Nat → FiniteState → List Point → Point × List Point
  | 0,s,past => (s.pos,s.pos :: past)
  | n+1,s,past => observeWindow n s.step (s.pos :: past)

theorem observeWindow_exact (N : Nat) (s : FiniteState) (past : List Point) :
    (observeWindow N s past).1 = (run s.toState N).pos ∧
    ∀ p, p ∈ (observeWindow N s past).2 ↔
      p ∈ past ∨ ∃ j, j ≤ N ∧ (run s.toState j).pos = p := by
  induction N generalizing s past with
  | zero =>
    refine ⟨rfl,?_⟩
    intro p
    simp [observeWindow,FiniteState.toState,or_comm,eq_comm]
  | succ N ih =>
    rw [observeWindow]
    obtain ⟨hx,hm⟩ := ih s.step (s.pos::past)
    rw [FiniteState.toState_step] at hx hm
    refine ⟨?_,?_⟩
    · rw [show N+1=1+N by omega,run_add]; exact hx
    intro p
    rw [hm,List.mem_cons]
    constructor
    · rintro ((h|h)|⟨j,hj,h⟩)
      · exact Or.inr ⟨0,by omega,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨1+j,by omega,by rw [run_add]; exact h⟩
    · rintro (h|⟨j,hj,h⟩)
      · exact Or.inl (Or.inr h)
      cases j with
      | zero => exact Or.inl (Or.inl h.symm)
      | succ j =>
        rw [show j+1=1+j by omega,run_add] at h
        exact Or.inr ⟨j,by omega,h⟩

private def sampleGate (r : Direction) (X Y B : Int) (p : Point) : Bool :=
  let q := rotatePoint r p
  decide (X-1 ≤ q.1 → q.1 ≤ Y → B ≤ weight q ∧ weight q ≤ B+11)

private theorem sampleGate_exact (s : FiniteState) (N : Nat) (r : Direction) (X Y B : Int) :
    (observeWindow N s []).2.all (sampleGate r X Y B) = true ↔
    RectangleGuard (rotateState r s.toState) X Y B (B+11) N := by
  simp only [List.all_eq_true,(observeWindow_exact N s []).2,List.not_mem_nil,
    false_or,sampleGate,decide_eq_true_eq]
  constructor
  · intro h j hj
    rw [rotate_run]
    exact h _ ⟨j,hj,rfl⟩
  · rintro h _ ⟨j,hj,rfl⟩
    have := h j hj
    rw [rotate_run] at this
    exact this

private def viewWindow (s : FiniteState) (obs : Point × List Point)
    (r : Direction) (k : Nat) : Bool :=
  let p := rotatePoint r obs.1
  let X := p.1 - k - 5
  decide ((rotatePoint r s.pos).1 < X) &&
    s.black.all (fun q => decide ((rotatePoint r q).1 < X)) &&
    (List.range 12).any (fun j => obs.2.all (sampleGate r X p.1 (weight p - j)))

private theorem viewWindow_exact (s : FiniteState) (N : Nat) (r : Direction) (k : Nat) :
    viewWindow s (observeWindow N s []) r k = true ↔
      ∃ X B, WindowAt (rotateState r s.toState) k X B N ∧
        (run (rotateState r s.toState) N).pos.1 = X+k+5 := by
  let t := rotateState r s.toState
  let p := (run t N).pos
  let X := p.1 - k - 5
  have he : p.1 = X+k+5 := by dsimp [X]; omega
  have hobs : rotatePoint r (observeWindow N s []).1 = p := by
    rw [(observeWindow_exact N s []).1]
    dsimp [p,t]
    rw [rotate_run]
    rfl
  unfold viewWindow
  rw [hobs]
  simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range,sampleGate_exact]
  simp only [List.all_eq_true,decide_eq_true_eq]
  have hclear : (∀ q ∈ s.black, (rotatePoint r q).1 < X) ↔
      ∀ q : Point, X ≤ q.1 → t.board q = false := by
    constructor
    · intro h q hq
      change decide (rotatePoint (inverseRotation r) q ∈ s.black) = false
      apply decide_eq_false
      intro hmem
      have hh := h _ hmem
      rw [inverse_rotatePoint] at hh
      omega
    · intro h q hq
      by_cases hx : X ≤ (rotatePoint r q).1
      · have hh := h _ hx
        simp [t,rotateState,FiniteState.toState,hq] at hh
      · omega
  change (t.pos.1 < X ∧ (∀ q ∈ s.black, (rotatePoint r q).1 < X)) ∧
    (∃ i : Nat, i < 12 ∧ RectangleGuard t X p.1 (weight p - i) (weight p - i + 11) N) ↔ _
  rw [hclear]
  constructor
  · rintro ⟨⟨hw,hb⟩,i,_,hg⟩
    rw [he] at hg
    exact ⟨X,weight p-i,⟨hw,hb,hg,Int.le_of_eq he.symm⟩,he⟩
  · rintro ⟨Y,B,⟨hw,hb,hg,_⟩,hY⟩
    change p.1 = Y+k+5 at hY
    have hXY : Y = X := by omega
    subst Y
    have hbound := hg N (Nat.le_refl _) (by change X-1 ≤ p.1; omega) (Int.le_of_eq he)
    change B ≤ weight p ∧ weight p ≤ B+11 at hbound
    refine ⟨⟨hw,hb⟩,(weight p-B).toNat,by omega,?_⟩
    rw [show weight p-((weight p-B).toNat : Int) = B by omega,he]
    exact hg

/-- Test at a specified time. For any fixed budget k, the work after the
one trajectory simulation is linear in the observed trace length. -/
def detectWindow (s : FiniteState) (k N : Nat) : Bool :=
  let obs := observeWindow N s []
  [Direction.north,.east,.south,.west].any (fun r => viewWindow s obs r k)

theorem detectWindow_exact (s : FiniteState) (k N : Nat) :
    detectWindow s k N = true ↔ ∃ r X B, WindowAt (rotateState r s.toState) k X B N ∧
      (run (rotateState r s.toState) N).pos.1 = X+k+5 := by
  simp only [detectWindow,List.any_eq_true,viewWindow_exact]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨r,by cases r <;> simp,h⟩

private theorem aligned_capture {s : State} (hs : EventuallyStandard s) :
    ∃ r B T, EscapesEast (rotateState r s) ∧ ∀ i, T ≤ i →
      B ≤ weight (run (rotateState r s) i).pos ∧ weight (run (rotateState r s) i).pos ≤ B+10 := by
  obtain ⟨r,B,T,h⟩ := standard_captured_ten hs
  rcases strip_tail_escapes_one_end (rotateState r s) B 10 T h with he | hw
  · exact ⟨r,B,T,he,h⟩
  · have hf : rotateState (rotateDir .south r) s = rotateState .south (rotateState r s) := by
      obtain ⟨b,p,d⟩ := s
      cases r <;> cases d <;> simp [rotateState, rotateDir, inverseRotation,
        rotatePoint, Direction.right, Direction.left]
    refine ⟨rotateDir .south r,-B-10,T,?_,?_⟩
    · rw [hf]
      intro x
      obtain ⟨M,hM⟩ := hw (-x)
      refine ⟨M,fun i hi => ?_⟩
      rw [rotate_run]
      change x < -(run (rotateState r s) i).pos.1
      have := hM i hi
      omega
    · intro i hi
      rw [hf,rotate_run]
      have := h i hi
      change -B-10 ≤ weight (rotatePoint .south (run (rotateState r s) i).pos) ∧
        weight (rotatePoint .south (run (rotateState r s) i).pos) ≤ -B-10+10
      simp only [rotatePoint,weight] at this ⊢
      omega

/-- Completeness is stronger than eventual success once: all sufficiently
late observations succeed, independently of any roster axiom or check. -/
theorem detectWindow_eventually {s : FiniteState} (hs : EventuallyStandard s.toState) (k : Nat) :
    ∃ M, ∀ N, M ≤ N → detectWindow s k N = true := by
  obtain ⟨r,B,T,he,h⟩ := aligned_capture hs
  let t := rotateState r s.toState
  obtain ⟨x,hw,hb⟩ := fresh_east_cut (finiteSupport_rotate s.finiteSupport r)
  obtain ⟨M,hM⟩ := he (x + T + k + 7)
  refine ⟨M,?_⟩
  intro N hN
  let X := (run t N).pos.1 - k - 5
  have hX : x+T+2 ≤ X := by
    have h' := hM N hN
    dsimp [X,t]
    omega
  have hx : (run t N).pos.1 = X+k+5 := by dsimp [X]; omega
  apply (detectWindow_exact ..).2
  refine ⟨r,X,B,⟨by omega,fun p hp => hb p (by omega),?_,Int.le_of_eq hx.symm⟩,hx⟩
  intro i _ hl _
  have hi : T ≤ i := by
    have := crossing_displacement (rotateState r s.toState) i
    omega
  have := h i hi
  omega

theorem detectWindow_sound {D : Row → Prop} {k N : Nat}
    (hr : Roster D) (hu : TimedRight D k) {s : FiniteState}
    (h : detectWindow s k N = true) : EventuallyStandard s.toState := by
  obtain ⟨r,X,B,hw,_⟩ := (detectWindow_exact ..).1 h
  exact standard_of_window hr hu ⟨r,X,B,N,hw⟩

theorem standard_iff_detectWindow {D : Row → Prop} {k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, detectWindow s k N = true := by
  constructor
  · intro hs
    obtain ⟨M,hM⟩ := detectWindow_eventually hs k
    exact ⟨M,hM M (Nat.le_refl _)⟩
  · rintro ⟨N,h⟩
    exact detectWindow_sound hr hu h

theorem detectWindow_dichotomy {D : Row → Prop} {k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (s : FiniteState) :
    (∀ N, detectWindow s k N = false) ∨ (∃ M, ∀ N, M ≤ N → detectWindow s k N = true) := by
  by_cases hs : EventuallyStandard s.toState
  · exact Or.inr (detectWindow_eventually hs k)
  · refine Or.inl ?_
    intro N
    cases h : detectWindow s k N
    · rfl
    · exact (hs (detectWindow_sound hr hu h)).elim

#print axioms detectWindow_exact
#print axioms detectWindow_eventually
#print axioms standard_iff_detectWindow
#print axioms detectWindow_dichotomy

end LangtonsAnt.WidthTen
