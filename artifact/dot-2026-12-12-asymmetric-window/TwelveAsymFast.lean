import TwelveAsymWindow
import WideWindowBridge

/-!
# Executable asymmetric span-thirteen detector

One simulation, then at most four linear passes over the observed trace.
The lower extremum uses all 24 columns; the upper uses only the final
18 columns. The observed endpoint lies in both windows. A finite hit
is sufficient and every standard highway eventually passes all tests.
-/

namespace LangtonsAnt.Twelve.Energy.Certified
open WideWindow
open WidthTen (observeWindow observeWindow_exact)

def slope (s : State) (X B : Int) (N : Nat) : Prop :=
  s.pos.1 < X-5 ∧ (∀ p : Point, X-5 ≤ p.1 → s.board p=false) ∧
  (∀ i, i≤N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
    B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+13)) ∧
  (run s N).pos.1 = X+17

private def addSample (r : Direction) (X : Int) (q : Int × Int) (p : Point) : Int × Int :=
  let u := rotatePoint r p
  if X-6 ≤ u.1 ∧ u.1 ≤ X+17 then
    (min q.1 (weight u), if X ≤ u.1 then max q.2 (weight u) else q.2)
  else q

private theorem sample_iff (r : Direction) (X B : Int) (xs : List Point) (q : Int × Int) :
    B ≤ (xs.foldl (addSample r X) q).1 ∧ (xs.foldl (addSample r X) q).2 ≤ B+13 ↔
      (B ≤ q.1 ∧ q.2 ≤ B+13) ∧ ∀ p ∈ xs, let u := rotatePoint r p
        X-6 ≤ u.1 → u.1 ≤ X+17 → B ≤ weight u ∧ (X ≤ u.1 → weight u ≤ B+13) := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    rw [←and_assoc]
    apply and_congr_left
    intro _
    simp only [addSample]
    split
    · split <;> simp only [Int.le_min,Int.max_le] <;> omega
    · omega

private def viewSlope (s : FiniteState) (obs : Point × List Point) (r : Direction) : Bool :=
  let p := rotatePoint r obs.1
  let X := p.1-17
  let q := obs.2.foldl (addSample r X) (weight p,weight p)
  decide ((rotatePoint r s.pos).1 < X-5) &&
    s.black.all (fun v => decide ((rotatePoint r v).1 < X-5)) &&
    decide (q.2 ≤ q.1+13)

private theorem viewSlope_iff (s : FiniteState) (N : Nat) (r : Direction) :
    viewSlope s (observeWindow N s []) r = true ↔
      ∃ X B, slope (rotateState r s.toState) X B N := by
  let t := rotateState r s.toState
  let p := (run t N).pos
  let X := p.1-17
  let q := (observeWindow N s []).2.foldl (addSample r X) (weight p,weight p)
  have he : p.1=X+17 := by dsimp [X];omega
  have hp : rotatePoint r (observeWindow N s []).1 = p := by
    rw [(observeWindow_exact N s []).1]
    dsimp [p,t]
    rw [rotate_run]
    rfl
  have hclear : (∀ v ∈ s.black, (rotatePoint r v).1 < X-5) ↔
      ∀ v : Point, X-5 ≤ v.1 → t.board v=false := by
    constructor
    · intro h v hv
      change decide (rotatePoint (inverseRotation r) v ∈ s.black) = false
      apply decide_eq_false
      intro hmem
      have hh := h _ hmem
      rw [inverse_rotatePoint] at hh
      omega
    · intro h v hv
      by_cases hx : X-5 ≤ (rotatePoint r v).1
      · have hh := h _ hx
        simp [t,rotateState,FiniteState.toState,hv] at hh
      · omega
  have hfold (B : Int) :
      B ≤ q.1 ∧ q.2 ≤ B+13 ↔ ∀ i, i≤N →
        X-6 ≤ (run t i).pos.1 → (run t i).pos.1 ≤ X+17 →
        B ≤ weight (run t i).pos ∧ (X ≤ (run t i).pos.1 → weight (run t i).pos ≤ B+13) := by
    unfold q
    rw [sample_iff]
    simp only [(observeWindow_exact N s []).2,List.not_mem_nil,false_or]
    constructor
    · intro h i hi
      dsimp only [t]
      rw [rotate_run]
      exact h.2 _ ⟨i,hi,rfl⟩
    · intro h
      have hw := h N (Nat.le_refl _) (by change X-6 ≤ p.1;omega) (Int.le_of_eq he)
      refine ⟨⟨hw.1,hw.2 (by change X ≤ p.1;omega)⟩,?_⟩
      rintro _ ⟨i,hi,rfl⟩
      have hg := h i hi
      dsimp only [t] at hg
      rw [rotate_run] at hg
      exact hg
  unfold viewSlope
  rw [hp]
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  change (t.pos.1 < X-5 ∧ (∀ v ∈ s.black, (rotatePoint r v).1 < X-5)) ∧
    q.2 ≤ q.1+13 ↔ ∃ Y B, slope t Y B N
  rw [hclear]
  constructor
  · rintro ⟨⟨hw,hb⟩,hh⟩
    exact ⟨X,q.1,hw,hb,(hfold _).1 ⟨Int.le_refl _,hh⟩,he⟩
  · rintro ⟨Y,B,hw,hb,hg,hY⟩
    change p.1=Y+17 at hY
    have hXY : Y=X := by omega
    subst Y
    have hh := (hfold _).2 hg
    exact ⟨⟨hw,hb⟩,by omega⟩

def asymFast (s : FiniteState) (N : Nat) : Bool :=
  let obs := observeWindow N s []
  [Direction.north,.east,.south,.west].any (viewSlope s obs)

theorem asymFast_spec (s : FiniteState) (N : Nat) :
    asymFast s N = true ↔ ∃ r X B, slope (rotateState r s.toState) X B N := by
  simp only [asymFast,List.any_eq_true,viewSlope_iff]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨r,by cases r <;> simp,h⟩

/-- At the same observation time, every symmetric detector of span at
most thirteen over at least 24 columns is subsumed. -/
theorem asymFast_of_fast {s : FiniteState} {W M k N : Nat}
    (hW : W ≤ 13) (hL : 23 ≤ M+k) (h : fast s W M k N = true) :
    asymFast s N = true := by
  rw [fast_eq_detect,detect_exact] at h
  obtain ⟨r,X,B,⟨hx,hf,hg,_⟩,he⟩ := h
  apply (asymFast_spec ..).2
  refine ⟨r,X+k-17,B,by omega,fun p hp => hf p (by omega),?_,by omega⟩
  intro i hi hl hu
  have := hg i hi (by omega) (by omega)
  omega

theorem asymFast_sound {s : FiniteState} {N : Nat}
    (h : asymFast s N = true) : EventuallyStandard s.toState := by
  rw [asymFast_spec] at h
  obtain ⟨r,X,B,hx,hf,hg,he⟩ := h
  obtain ⟨T,hT⟩ := standard_thirteen (X:=X) (B:=B) (N:=N) hx hf
    (fun i hi hl hu => (hg i hi hl hu).1)
    (fun i hi hl hu => (hg i hi (by omega) hu).2 hl) (Int.le_of_eq he.symm)
  have h' := hT.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  exact ⟨T,_,by cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation],h'⟩

theorem asymFast_eventually {s : FiniteState} (hs : EventuallyStandard s.toState) :
    ∃ L, ∀ N, L ≤ N → asymFast s N = true := by
  obtain ⟨L,hL⟩ := detect_eventually hs 13 6 17 (by decide)
  refine ⟨L,fun N hN => ?_⟩
  apply asymFast_of_fast (W:=13) (M:=6) (k:=17) (by decide) (by decide)
  rw [fast_eq_detect]
  exact hL N hN

theorem asymFast_exact (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, asymFast s N = true := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := asymFast_eventually h
    exact ⟨L,hL L (Nat.le_refl _)⟩
  · rintro ⟨N,hN⟩
    exact asymFast_sound hN

theorem fast_thirteen_17_exact (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, fast s 13 6 17 N = true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := detect_eventually h 13 6 17 (by decide)
    exact ⟨N,by rw [fast_eq_detect];exact hN N (Nat.le_refl _)⟩
  · rintro ⟨N,hN⟩
    exact asymFast_sound (asymFast_of_fast (by decide) (by decide) hN)

theorem conjecture_iff_asymFast :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, asymFast s N = true := by
  rw [WidthTen.Certified.conjecture_iff_detector_thirteen]
  constructor
  · intro h s
    exact (asymFast_exact s).1 ((WidthTen.Certified.standard_iff_detector_thirteen s).2 (h s))
  · intro h s
    exact (WidthTen.Certified.standard_iff_detector_thirteen s).1 ((asymFast_exact s).2 (h s))

#print axioms asymFast_spec
#print axioms asymFast_of_fast
#print axioms asymFast_sound
#print axioms asymFast_eventually
#print axioms asymFast_exact
#print axioms fast_thirteen_17_exact
#print axioms conjecture_iff_asymFast

end LangtonsAnt.Twelve.Energy.Certified

