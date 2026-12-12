import StripEndpoint

/-!
# The sharp width-three rectangle bound for H ≥ 4

The two pairs of extreme rows are disjoint. Every interior horizontal
step pairs a middle cell and an edge cell. Only an unmatched initial
or final position can cost an extra visit, and an endpoint inside the
interior cannot also contribute an endpoint bonus to either extreme pair.
-/

namespace LangtonsAnt.StripRow
open Endpoint

variable {X B L U : Int} {s : State} {n H : Nat}

def middle (L U y : Int) : Bool := decide (L<y ∧ y<U)

def bitCost (b : Bool) : Nat := if b then 1 else 0

private def core (p : Int → Bool) (X : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => core p X s n +
    if (run s n).pos.1=X ∧ p (run s n).pos.2 then 1 else 0

private def surplus (p : Int → Bool) (X : Int) (s : State) : Int :=
  if p s.pos.2 then (if s.pos.1=X then -1 else 1) else 0

private def opening (p : Int → Bool) (X : Int) (s : State) : Int :=
  if s.dir.horizontal then surplus p X s else 0

private def closing (p : Int → Bool) (X : Int) (s : State) : Int :=
  if s.dir.horizontal then 0 else surplus p X s

private theorem ends (p : Int → Bool) (X : Int) (s : State) :
    opening p X s ≤ bitCost (p s.pos.2) ∧ closing p X s ≤ bitCost (p s.pos.2) := by
  unfold opening closing surplus bitCost
  cases s.dir.horizontal <;> cases p s.pos.2 <;> simp <;> split <;> omega

private theorem cancel (p : Int → Bool) (hb : X-1 ≤ s.pos.1 ∧ s.pos.1 ≤ X+1)
    (ht : X-1 ≤ (step s).pos.1 ∧ (step s).pos.1 ≤ X+1) :
    closing p X s + opening p X (step s) = 0 := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [opening,closing,surplus,step,hd,hc,Direction.horizontal,move,turn,
      Direction.left,Direction.right] at ht ⊢ <;>
    cases p s.pos.2 <;> simp <;> split <;> split <;> omega

private theorem single_charge (p : Int → Bool) (X : Int) (s : State) :
    (bitCost (p s.pos.2) : Int) =
      2*↑(if s.pos.1=X ∧ p s.pos.2 then 1 else (0:Nat)) +
        opening p X s + closing p X s := by
  unfold opening closing surplus bitCost
  cases s.dir.horizontal <;> cases p s.pos.2 <;> by_cases h : s.pos.1=X <;> simp [h]

private theorem account (p : Int → Bool) (hb : Band X s (n+1)) :
    (count p s (n+1) : Int) =
      2*core p X s (n+1) + opening p X s + closing p X (run s n) := by
  induction n with
  | zero =>
    rw [count_single,core,core,run_zero,Nat.zero_add]
    exact single_charge p X s
  | succ n ih =>
    have he := ih (hb.front (by omega))
    have hc := cancel p (hb n (by omega)) (hb (n+1) (by omega))
    have hz := single_charge p X (run s (n+1))
    rw [count_add,count_single,core]
    rw [← run_succ] at hc
    unfold bitCost at hz
    omega

theorem count_partition (s : State) (n : Nat) (h : L<U) :
    count (low L) s n + count (middle L U) s n + count (high U) s n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_add,count_add (middle L U),count_add (high U),count_single,count_single,count_single]
    simp only [low,middle,high,decide_eq_true_eq]
    split <;> split <;> split <;> omega

private theorem core_partition (X : Int) (s : State) (n : Nat) (h : L<U) :
    core (middle L U) X s n + above X U s n = above X (L+1) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [core,above,above]
    simp only [middle,decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem above_gap (n k : Nat) (hb : Band X s n) (Y : Int) :
    above X Y s n ≤ 5*k + above X (Y+k) s n := by
  induction k generalizing Y with
  | zero => simp
  | succ k ih =>
    have ht := ih (Y+1)
    rw [show Y+1+k=Y+↑(k+1:Nat) by omega] at ht
    have := middle_five hb Y
    rw [above_split]
    omega

theorem middle_cost (hb : Band X s (n+1)) (h : L<U) :
    count (middle L U) s (n+1) ≤ 10*(U-L-1).toNat +
      bitCost (middle L U s.pos.2) + bitCost (middle L U (run s n).pos.2) := by
  have he := account (middle L U) hb
  have h₁ := (ends (middle L U) X s).1
  have h₂ := (ends (middle L U) X (run s n)).2
  have hh := core_partition X s (n+1) h
  have ha := above_gap _ (U-L-1).toNat hb (L+1)
  rw [show L+1+↑(U-L-1).toNat=U by omega] at ha
  omega

private theorem endpoint_cost (h : L<U) (x : Int) (a b : Bool) :
    fee a (low L x) + fee b (high U x) + bitCost (middle L U x) ≤
      if a || b then 4 else 3 := by
  cases a <;> cases b <;>
    simp [fee,bitCost,middle,low,high] <;> split <;> split <;> split <;> omega

private theorem fee_sum (s : State) (X B : Int) (H : Nat) :
    let a := aligned s X (B+1)
    let b := aligned s X (B+H-2)
    (if a || b then 4 else 3) + (if !a || !b then 4 else 3) + H%2 ≤ 8 := by
  by_cases he : H%2=0
  · simp only [he]
    split <;> split <;> omega
  have ht : aligned s X (B+H-2) = aligned s X (B+1) := by
    unfold aligned
    rw [show (X+(B+H-2))%2=(X+(B+1))%2 by omega]
  simp only [ht]
  cases aligned s X (B+1) <;> simp <;> omega

/-- The parity loss for odd heights comes from the two aligned
boundary tables charging their larger fee at the same endpoint. -/
theorem rectangle_parity (hb : Band X s n) (hH : 4 ≤ H)
    (hr : ∀ i, i<n → B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) :
    n+12+H%2 ≤ 10*H := by
  cases n with
  | zero => omega
  | succ n =>
    let L := B+1
    let U := B+H-2
    have hgap : L<U := by unfold L U; omega
    have hsize : (U-L-1).toNat=H-4 := by unfold L U; omega
    have hl := low_bound (Y:=L) hb
      (fun i hi => by have := (hr i (by omega)).1; unfold L; omega)
    have hu := high_bound (Y:=U) hb
      (fun i hi => by have := (hr i (by omega)).2; unfold U; omega)
    have hm := middle_cost hb hgap
    rw [hsize] at hm
    have he := count_partition s (n+1) hgap
    have hf := endpoint_cost hgap s.pos.2 (aligned s X L) (aligned s X U)
    have hg := endpoint_cost hgap (run s n).pos.2 (!(aligned s X L)) (!(aligned s X U))
    have hh := fee_sum s X B H
    dsimp only at hh
    unfold L U at *
    omega

theorem escape_parity (s : State) (X B : Int) (H : Nat) (hH : 4 ≤ H) :
    ∃ i, i ≤ 10*H-12-H%2 ∧
      ((run s i).pos.1 < X-1 ∨ X+1 < (run s i).pos.1 ∨
        (run s i).pos.2 < B ∨ B+H ≤ (run s i).pos.2) := by
  let N := 10*H-12-H%2
  by_cases h : ∀ i, i<N+1 →
      X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+1 ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H
  · have hb : Band X s (N+1) := fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩
    have := rectangle_parity hb hH (fun i hi => (h i hi).2.2)
    unfold N at this
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripRow
