import HammingDomino

/-!
# Arbitrarily long two-column excursions costing only two cells

For every h a finite vertical lane of height h with a turning row
admits a segment of length 4h+2. All through rows are restored, and
only the two cells of the turning row are changed. Thus the no-chord
property for one-cell differences cannot extend to distance two.
-/
namespace LangtonsAnt.Hamming.Lane

def cell (b : Bool) (y : Int) : Point := (if b then 1 else 0,y)

def swapRow (B : Board) (y : Int) := flip (flip B (cell false y)) (cell true y)

theorem row (B : Board) (b : Bool) (y : Int) :
    swapRow B y (cell b y) = !(B (cell b y)) := by
  cases b <;> simp [swapRow,flip,cell]

theorem away (B : Board) (y : Int) (p : Point) (h : p.2 ≠ y) : swapRow B y p = B p := by
  have hn (b : Bool) : p ≠ cell b y := fun he => h (congrArg Prod.snd he)
  rw [swapRow,flip_other _ (hn true),flip_other _ (hn false)]

theorem sandwich (B : Board) (y z : Int) (h : y ≠ z) :
    swapRow (swapRow (swapRow B y) z) y = swapRow B z := by
  funext p
  by_cases he : p.2 = y
  · have hn : p.2 ≠ z := by omega
    by_cases hf : p = cell false y
    · subst p
      rw [row,away _ _ _ hn,row,away _ _ _ hn,Bool.not_not]
    by_cases ht : p = cell true y
    · subst p
      rw [row,away _ _ _ hn,row,away _ _ _ hn,Bool.not_not]
    have hs (C : Board) : swapRow C y p = C p := by
      rw [swapRow,flip_other _ ht,flip_other _ hf]
    rw [hs,away _ _ _ hn,hs,away _ _ _ hn]
  · rw [away _ _ _ he]
    change flip (flip (swapRow B y) (cell false z)) (cell true z) p =
      flip (flip B (cell false z)) (cell true z) p
    simp only [flip,away B y p he]

private theorem commute (B : Board) (y : Int) :
    flip (flip B (cell true y)) (cell false y) = swapRow B y := by
  funext p
  by_cases hf : p = cell false y
  · subst p; simp [swapRow,flip,cell]
  by_cases ht : p = cell true y
  · subst p; simp [swapRow,flip,cell]
  · simp [swapRow,flip,hf,ht]

private theorem pair {B : Board} {y : Int} {b : Bool} (d : Direction)
    (hs : d = .north ∨ d = .south)
    (h : B (cell b y) = if d = .north then b else !b) :
    run ⟨B,cell b y,d⟩ 2 =
      if B (cell (!b) y) = b then ⟨swapRow B y,cell (!b) (y-1),.south⟩
      else ⟨swapRow B y,cell (!b) (y+1),.north⟩ := by
  have hu : flip B (cell b y) (cell (!b) y) = B (cell (!b) y) :=
    flip_other _ (by cases b <;> simp [cell])
  have hv : flip (flip B (cell b y)) (cell (!b) y) = swapRow B y := by
    cases b
    · rfl
    · exact commute _ _
  have ht (e : Direction) (hb : move (cell b y) e = cell (!b) y)
      (he : turn (B (cell b y)) d = e)
      (hu' : e = (if b then Direction.west else Direction.east)) :
      run ⟨B,cell b y,d⟩ 1 = ⟨flip B (cell b y),cell (!b) y,
        if b then Direction.west else Direction.east⟩ := by
    simp only [run_succ,run_zero,step,he,hb]
    rw [hu']
  have hh := ht (if b then Direction.west else Direction.east)
    (by cases b <;> simp [cell,move]) (by
      rw [h]
      rcases hs with rfl | rfl <;> cases b <;> rfl) rfl
  rw [show 2 = 1+1 by rfl,run_succ,hh]
  simp only [step,hu,hv]
  cases hc : B (cell (!b) y) <;> cases b <;> rfl

def top : Bool → Nat → Bool
  | b,0 => b
  | b,h+1 => top (!b) h

def Ready (B : Board) (b : Bool) (y : Int) (h : Nat) : Prop :=
  (∀ j : Nat, j < h → ∀ a, B (cell a (y+j)) = a) ∧
  (∀ a, B (cell a (y+h)) = top b h)

theorem excursion (B : Board) (b : Bool) (y : Int) (h : Nat) (hr : Ready B b y h) :
    run ⟨B,cell b y,.north⟩ (4*h+2) =
      ⟨swapRow B (y+h),cell (!b) (y-1),.south⟩ := by
  induction h generalizing B b y with
  | zero =>
    have hx : ∀ a, B (cell a y) = b := by simpa [top] using hr.2
    have hs := pair (B := B) (b := b) (y := y) .north (Or.inl rfl) (hx b)
    rw [ite_eq_left (hx _)] at hs
    simpa using hs
  | succ h ih =>
    have hx : ∀ a, B (cell a y) = a := by simpa using hr.1 0 (by omega)
    have hs := pair (B := B) (b := b) (y := y) .north (Or.inl rfl) (hx b)
    rw [ite_eq_right (by rw [hx];cases b <;> decide)] at hs
    have hu : Ready (swapRow B y) (!b) (y+1) h := by
      constructor
      · intro j hj a
        rw [away _ _ _ (by simp [cell];omega),show y+1+j = y+↑(j+1) by omega]
        exact hr.1 (j+1) (by omega) a
      · intro a
        rw [away _ _ _ (by simp [cell];omega),show y+1+h = y+↑(h+1) by omega]
        exact hr.2 a
    have hm := ih _ _ _ hu
    rw [Bool.not_not,show y+1-1 = y by omega] at hm
    let C := swapRow (swapRow B y) (y+1+h)
    have hv (a : Bool) : C (cell a y) = !a := by
      unfold C
      rw [away _ _ _ (by simp [cell];omega),row,hx]
    have hd := pair (B := C) (b := b) (y := y) .south (Or.inr rfl) (hv b)
    rw [ite_eq_left (by rw [hv,Bool.not_not])] at hd
    have hw : swapRow C y = swapRow B (y+↑(h+1)) := by
      unfold C
      rw [sandwich _ _ _ (by omega),show y+1+h=y+↑(h+1) by omega]
    rw [show 4*(h+1)+2 = (2 + (4*h+2)) + 2 by omega,run_add,run_add,hs,hm,hd,hw]

def seed (h : Nat) : State :=
  ⟨fun p => if (p.1 = 0 ∨ p.1 = 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ h then
      (if p.2 = h then top false h else decide (p.1 = 1))
    else false, cell false 0, .north⟩

theorem finite (h : Nat) : FiniteSupport (seed h).board := by
  refine ⟨LowBlack.square (h+1),fun p hp => ?_⟩
  unfold seed at hp
  simp only at hp
  split at hp
  · apply LowBlack.mem_square <;> omega
  · contradiction

theorem ready (h : Nat) : Ready (seed h).board false 0 h := by
  constructor
  · intro j hj a
    have hv : (j:Int) ≠ h := by omega
    cases a <;> simp [seed,cell,show (j:Int) ≤ h by omega,hv]
  · intro a
    cases a <;> simp [seed,cell]

theorem distant_domino (h : Nat) :
    Twin (seed h) (run (seed h) (4*h+2)) (0,h) (1,h) := by
  have he : (run (seed h) (4*h+2)).board = swapRow (seed h).board h := by
    have hg := congrArg State.board (excursion _ _ _ _ (ready h))
    simpa [seed] using hg
  constructor
  · simp
  · rw [he]
    change _ ≠ swapRow (seed h).board h (cell false h)
    rw [row]
    simp [cell]
  · rw [he]
    change _ ≠ swapRow (seed h).board h (cell true h)
    rw [row]
    simp [cell]
  · intro p hp
    rw [he] at hp
    by_cases hf : p = cell false h
    · simp [hf,cell]
    by_cases ht : p = cell true h
    · simp [ht,cell]
    · rw [swapRow,flip_other _ ht,flip_other _ hf] at hp
      exact (hp rfl).elim

end LangtonsAnt.Hamming.Lane
