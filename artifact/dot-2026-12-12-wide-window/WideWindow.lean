import TenDetect

namespace LangtonsAnt.WideWindow
open DiagonalStrip
open WidthTen (observeWindow observeWindow_exact)

def Guard (s : State) (L Y B H : Int) (N : Nat) : Prop :=
  ∀ j, j ≤ N → L ≤ (run s j).pos.1 → (run s j).pos.1 ≤ Y →
    B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H

def Window (s : State) (W M k : Nat) (X B : Int) (N : Nat) : Prop :=
  s.pos.1 < X-M ∧ (∀ p : Point, X-M ≤ p.1 → s.board p = false) ∧
  Guard s (X-M) (X+k) B (B+W) N ∧ X+k ≤ (run s N).pos.1

private def sampleGate (W : Nat) (r : Direction) (L Y B : Int) (p : Point) : Bool :=
  let q := rotatePoint r p
  decide (L ≤ q.1 → q.1 ≤ Y → B ≤ weight q ∧ weight q ≤ B+W)

private theorem sampleGate_exact (s : FiniteState) (N W : Nat) (r : Direction) (L Y B : Int) :
    (observeWindow N s []).2.all (sampleGate W r L Y B) = true ↔
    Guard (rotateState r s.toState) L Y B (B+W) N := by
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
    (r : Direction) (W M k : Nat) : Bool :=
  let p := rotatePoint r obs.1
  let X := p.1 - k
  decide ((rotatePoint r s.pos).1 < X-M) &&
    s.black.all (fun q => decide ((rotatePoint r q).1 < X-M)) &&
    (List.range (W+1)).any (fun j => obs.2.all (sampleGate W r (X-M) p.1 (weight p - j)))

private theorem viewWindow_exact (s : FiniteState) (N : Nat) (r : Direction) (W M k : Nat) :
    viewWindow s (observeWindow N s []) r W M k = true ↔
      ∃ X B, Window (rotateState r s.toState) W M k X B N ∧
        (run (rotateState r s.toState) N).pos.1 = X+k := by
  let t := rotateState r s.toState
  let p := (run t N).pos
  let X := p.1 - k
  have he : p.1 = X+k := by dsimp [X]; omega
  have hobs : rotatePoint r (observeWindow N s []).1 = p := by
    rw [(observeWindow_exact N s []).1]
    dsimp [p,t]
    rw [rotate_run]
    rfl
  unfold viewWindow
  rw [hobs]
  simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range,sampleGate_exact]
  simp only [List.all_eq_true,decide_eq_true_eq]
  have hclear : (∀ q ∈ s.black, (rotatePoint r q).1 < X-M) ↔
      ∀ q : Point, X-M ≤ q.1 → t.board q = false := by
    constructor
    · intro h q hq
      change decide (rotatePoint (inverseRotation r) q ∈ s.black) = false
      apply decide_eq_false
      intro hmem
      have hh := h _ hmem
      rw [inverse_rotatePoint] at hh
      omega
    · intro h q hq
      by_cases hx : X-M ≤ (rotatePoint r q).1
      · have hh := h _ hx
        simp [t,rotateState,FiniteState.toState,hq] at hh
      · omega
  change (t.pos.1 < X-M ∧ (∀ q ∈ s.black, (rotatePoint r q).1 < X-M)) ∧
    (∃ i : Nat, i < W+1 ∧ Guard t (X-M) p.1 (weight p - i) (weight p - i + W) N) ↔ _
  rw [hclear]
  constructor
  · rintro ⟨⟨hw,hb⟩,i,_,hg⟩
    rw [he] at hg
    exact ⟨X,weight p-i,⟨hw,hb,hg,Int.le_of_eq he.symm⟩,he⟩
  · rintro ⟨Y,B,⟨hw,hb,hg,_⟩,hY⟩
    change p.1 = Y+k at hY
    have hXY : Y = X := by omega
    subst Y
    have hbound := hg N (Nat.le_refl _) (by change X-M ≤ p.1; omega) (Int.le_of_eq he)
    change B ≤ weight p ∧ weight p ≤ B+W at hbound
    refine ⟨⟨hw,hb⟩,(weight p-B).toNat,by omega,?_⟩
    rw [show weight p-((weight p-B).toNat : Int) = B by omega,he]
    exact hg

/-- Test at a specified time. For any fixed span W, the work after the
one trajectory simulation is linear in the observed trace length. -/
def detect (s : FiniteState) (W M k N : Nat) : Bool :=
  let obs := observeWindow N s []
  [Direction.north,.east,.south,.west].any (fun r => viewWindow s obs r W M k)

theorem detect_exact (s : FiniteState) (W M k N : Nat) :
    detect s W M k N = true ↔ ∃ r X B, Window (rotateState r s.toState) W M k X B N ∧
      (run (rotateState r s.toState) N).pos.1 = X+k := by
  simp only [detect,List.any_eq_true,viewWindow_exact]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨r,by cases r <;> simp,h⟩

private theorem aligned_capture {s : State} (hs : EventuallyStandard s) :
    ∃ r B T, EscapesEast (rotateState r s) ∧ ∀ i, T ≤ i →
      B ≤ weight (run (rotateState r s) i).pos ∧ weight (run (rotateState r s) i).pos ≤ B+10 := by
  obtain ⟨r,B,T,h⟩ := WidthTen.standard_captured_ten hs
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
theorem detect_eventually {s : FiniteState} (hs : EventuallyStandard s.toState) (W M k : Nat) (hW : 10 ≤ W) :
    ∃ L, ∀ N, L ≤ N → detect s W M k N = true := by
  obtain ⟨r,B,T,he,h⟩ := aligned_capture hs
  let t := rotateState r s.toState
  obtain ⟨x,hw,hb⟩ := fresh_east_cut (finiteSupport_rotate s.finiteSupport r)
  obtain ⟨L,hL⟩ := he (x + T + k + M + 2)
  refine ⟨L,?_⟩
  intro N hN
  let X := (run t N).pos.1 - k
  have hX : x+T+M+2 ≤ X := by
    have h' := hL N hN
    dsimp [X,t]
    omega
  have hx : (run t N).pos.1 = X+k := by dsimp [X]; omega
  apply (detect_exact ..).2
  refine ⟨r,X,B,⟨by omega,fun p hp => hb p (by omega),?_,Int.le_of_eq hx.symm⟩,hx⟩
  intro i _ hl _
  have hi : T ≤ i := by
    have := WidthTen.crossing_displacement (rotateState r s.toState) i
    omega
  have := h i hi
  omega

/-- One pass over the selected transverse coordinates, seeded by the
last observation, which is necessarily in the window. -/
def extremaUpdate (p : Int × Int) (w : Int) : Int × Int :=
  (min p.1 w, max p.2 w)

theorem extrema_iff (xs : List Int) (p : Int × Int) (B H : Int) :
    B ≤ (xs.foldl extremaUpdate p).1 ∧ (xs.foldl extremaUpdate p).2 ≤ H ↔
      (B ≤ p.1 ∧ p.2 ≤ H) ∧ ∀ x ∈ xs, B ≤ x ∧ x ≤ H := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [extremaUpdate, Int.le_min, Int.max_le, and_left_comm, and_assoc, and_comm]

def weights (r : Direction) (L Y : Int) (xs : List Point) : List Int :=
  (xs.map (rotatePoint r) |>.filter (fun p => decide (L ≤ p.1 ∧ p.1 ≤ Y))).map weight

theorem weights_exact (s : FiniteState) (N : Nat) (r : Direction) (L Y B H : Int) :
    (∀ x ∈ weights r L Y (observeWindow N s []).2, B ≤ x ∧ x ≤ H) ↔
      Guard (rotateState r s.toState) L Y B H N := by
  have mem (x : Int) :
      x ∈ weights r L Y (observeWindow N s []).2 ↔
      ∃ j ≤ N, let p := (run (rotateState r s.toState) j).pos
        L ≤ p.1 ∧ p.1 ≤ Y ∧ x=weight p := by
    simp only [weights,List.mem_map,List.mem_filter,decide_eq_true_eq,
      (observeWindow_exact N s []).2,List.not_mem_nil,false_or,rotate_run]
    constructor
    · rintro ⟨p,⟨⟨q,⟨j,hj,rfl⟩,rfl⟩,hl,hy⟩,rfl⟩
      exact ⟨j,hj,hl,hy,rfl⟩
    · rintro ⟨j,hj,hl,hy,rfl⟩
      exact ⟨_,⟨⟨_,⟨j,hj,rfl⟩,rfl⟩,hl,hy⟩,rfl⟩
  simp only [Guard]
  constructor
  · intro h j hj hl hy
    exact h _ ((mem _).2 ⟨j,hj,hl,hy,rfl⟩)
  · intro h x hx
    obtain ⟨j,hj,hl,hy,rfl⟩ := (mem x).1 hx
    exact h j hj hl hy

private def viewFast (s : FiniteState) (obs : Point × List Point)
    (r : Direction) (W M k : Nat) : Bool :=
  let p := rotatePoint r obs.1
  let L := p.1-k-M
  let q := (weights r L p.1 obs.2).foldl extremaUpdate (weight p,weight p)
  decide ((rotatePoint r s.pos).1 < L) &&
    s.black.all (fun v => decide ((rotatePoint r v).1 < L)) && decide (q.2 ≤ q.1+W)

private theorem viewFast_eq (s : FiniteState) (N : Nat) (r : Direction) (W M k : Nat) :
    viewFast s (observeWindow N s []) r W M k =
      viewWindow s (observeWindow N s []) r W M k := by
  let p := (run (rotateState r s.toState) N).pos
  let L := p.1-k-M
  let xs := weights r L p.1 (observeWindow N s []).2
  let q := xs.foldl extremaUpdate (weight p,weight p)
  have hp : rotatePoint r (observeWindow N s []).1 = p := by
    rw [(observeWindow_exact N s []).1]
    rw [show p=(run (rotateState r s.toState) N).pos from rfl,rotate_run]
    rfl
  unfold viewFast viewWindow
  rw [hp]
  apply congrArg (fun b => (decide ((rotatePoint r s.pos).1<L) &&
    s.black.all (fun v => decide ((rotatePoint r v).1<L))) && b)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.any_eq_true,List.mem_range,sampleGate_exact]
  change q.2 ≤ q.1+W ↔ ∃ j : Nat, j<W+1 ∧ Guard (rotateState r s.toState) L p.1
    (weight p-j) (weight p-j+W) N
  constructor
  · intro h
    have hh := (extrema_iff xs (weight p,weight p) q.1 (q.1+W)).1 ⟨Int.le_refl _,h⟩
    have hlo : q.1 ≤ weight p := hh.1.1
    have hhi : weight p ≤ q.1+W := hh.1.2
    refine ⟨(weight p-q.1).toNat,by omega,?_⟩
    rw [show weight p-((weight p-q.1).toNat : Int)=q.1 by omega]
    exact (weights_exact s N r L p.1 q.1 (q.1+W)).1 hh.2
  · rintro ⟨j,_,hh⟩
    have hw := hh N (Nat.le_refl _) (by dsimp [L,p]; omega) (Int.le_refl _)
    have hh' := (weights_exact s N r L p.1 (weight p-j) (weight p-j+W)).2 hh
    obtain ⟨hlo,hhi⟩ := (extrema_iff xs (weight p,weight p) (weight p-j) (weight p-j+W)).2 ⟨hw,hh'⟩
    change weight p-j ≤ q.1 at hlo
    change q.2 ≤ weight p-j+W at hhi
    omega

/-- A single trajectory simulation and a constant number of trace passes.
The cost of the geometry scan does not multiply by the span bound. -/
def fast (s : FiniteState) (W M k N : Nat) : Bool :=
  let obs := observeWindow N s []
  [Direction.north,.east,.south,.west].any (fun r => viewFast s obs r W M k)

theorem fast_eq_detect (s : FiniteState) (W M k N : Nat) :
    fast s W M k N = detect s W M k N := by
  simp only [fast,detect,viewFast_eq]

#print axioms fast_eq_detect
#print axioms detect_exact
#print axioms detect_eventually

end LangtonsAnt.WideWindow
