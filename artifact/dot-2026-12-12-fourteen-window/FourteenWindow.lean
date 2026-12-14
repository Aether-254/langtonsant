import FourteenWindowActive

/-!
# Thirty-six odd guard levels at budget 32

Let c = 2*X-B and use the aligned band B ≤ x+y ≤ B+14. The initial
board need be white only on the represented cells. Along the observed
passage, only q+4 odd offsets from c require a height check:
  c-7, c-5, …, c+2q-1.
The initial position is strictly below c-6 in lambda; it need not already
lie in the aligned band. Arbitrary excursions farther west are allowed.
The controller remains an explicit hypothesis.
-/
namespace LangtonsAnt.Fourteen.Window
open Corner
set_option maxHeartbeats 0

variable {X B : Int} {s : State} {a : Board} {q N : Nat}

theorem Clear.of_front
    (fresh : ∀ p, 2*X-B-6 ≤ lambda p → B≤weight p → weight p≤B+14 → a p=false) :
    Clear X B a := by
  have hz : ∀ high, Hidden high X B a 0 := by
    intro high x y h
    rw [Nat.zero_testBit]
    apply fresh
    · have hx : xx X (atXY X B x y)=x := by simp only [xx,atXY];omega
      have hy : yy X B (atXY X B x y)=y := by unfold yy atXY;simp only;omega
      exact near (high:=high) (by rw [hx,hy];exact h)
    · have := h.2.1;simp only [atXY,weight];omega
    · have := h.2.2.1;simp only [atXY,weight];omega
  refine ⟨?_,hz false,hz true⟩
  intro p h hh
  rw [Nat.zero_testBit]
  have hm := point_lambda X B p h
  unfold relLambda at hm
  have hw := point_weight X B p h
  exact fresh _ (by omega) (by omega) (by omega)

theorem Clear.of_columns
    (fresh : ∀ p : Point, X-3≤p.1 → B≤weight p → weight p≤B+14 → a p=false) :
    Clear X B a := by
  apply of_front
  intro p hp lo hi
  apply fresh _ _ lo hi
  unfold lambda at hp
  unfold weight at lo
  omega

def OddGuard (q : Nat) (X B : Int) (s : State) (N : Nat) : Prop :=
  ∀ i≤N, 2*X-B-7 ≤ lambda (run s i).pos →
    lambda (run s i).pos < 2*(X+(q:Int))-B →
    lambda (run s i).pos % 2 = (B+1)%2 →
    B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14

private theorem height_step (s : State) :
    weight s.pos-1 ≤ weight (step s).pos ∧ weight (step s).pos ≤ weight s.pos+1 := by
  change weight s.pos-1≤weight (move s.pos (step s).dir) ∧
    weight (move s.pos (step s).dir)≤weight s.pos+1
  cases (step s).dir <;> simp [move,weight] <;> omega

private theorem parity_step (s : State) :
    lambda (step s).pos % 2 = (lambda s.pos+1)%2 := by
  rw [change_step]
  cases (step s).dir <;> simp only [dLambda] <;> omega

theorem OddGuard.to_guard (hg : OddGuard q X B s N)
    (hw : lambda s.pos < 2*X-B-6)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    ∃ n≤N, lambda (run s n).pos=2*(X+(q:Int))-B ∧ Guard X B s n := by
  obtain ⟨n,_,hn,hit,early⟩ := first (X:=X+q) (B:=B) (by omega) far
  refine ⟨n,hn,hit,?_⟩
  intro i hi lo
  by_cases h : lambda (run s i).pos%2=(B+1)%2
  · have ih : i<n := by
      by_cases e : i=n
      · subst i;omega
      omega
    exact hg i (by omega) lo (early i ih) h
  cases i with
  | zero => rw [run_zero] at h lo;omega
  | succ k =>
    have hm := step_bounds (run s k)
    have hp := parity_step (run s k)
    rw [run_succ] at h lo ⊢
    have hv : lambda (run s k).pos%2=(B+1)%2 := by omega
    have hb := hg k (by omega) (by omega) (early k (by omega)) hv
    have ht := height_step (run s k)
    have ha : weight (run s k).pos%2=(B+1)%2 := by
      unfold weight;unfold lambda at hv;omega
    omega

theorem capture_odd (data : Control q)
    (hw : lambda s.pos < 2*X-B-6) (fresh : Clear X B s.board)
    (ha : (B+1)%2=axisParity s)
    (hg : OddGuard q X B s N)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    EventuallyStandard s := by
  obtain ⟨n,_,hit,g⟩ := hg.to_guard hw far
  exact capture_guard data hw fresh ha g (Int.le_of_eq hit.symm)

/-- An elementary formulation, one test at each of q+4 equally spaced
guard levels. Only the forward part of the initial band is assumed white. -/
theorem capture_slices (data : Control q)
    (hw : lambda s.pos < 2*X-B-6)
    (fresh : ∀ p, 2*X-B-6 ≤ lambda p → B≤weight p → weight p≤B+14 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<q+4 →
      lambda (run s i).pos=2*X-B-7+2*(j:Int) →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    EventuallyStandard s := by
  refine capture_odd data hw (Clear.of_front fresh) ha ?_ far
  intro i hi lo lt he
  let j := (lambda (run s i).pos-(2*X-B-7)).toNat/2
  exact hg i hi j (by unfold j;omega) (by unfold j;omega)

theorem capture32 (data : Control 32)
    (hw : lambda s.pos < 2*X-B-6)
    (fresh : ∀ p, 2*X-B-6 ≤ lambda p → B≤weight p → weight p≤B+14 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<36 →
      lambda (run s i).pos=2*X-B-7+2*(j:Int) →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+32)-B ≤ lambda (run s N).pos) :
    EventuallyStandard s :=
  capture_slices data hw fresh ha hg (by omega)

#print axioms OddGuard.to_guard
#print axioms capture_odd
#print axioms capture_slices
#print axioms capture32

end LangtonsAnt.Fourteen.Window
