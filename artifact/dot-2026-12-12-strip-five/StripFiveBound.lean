import StripFiveCuts

/-!
# Quadratic residence bound for 5 × H rectangles

No restrictions are imposed on the starting state. The sum of the
distances of the H−1 internal cuts to the nearer boundary is ⌊H²/4⌋.
Each cut permits at most 12 such units plus two end effects.
-/

namespace LangtonsAnt.StripFive

variable {X Y B : Int} {s : State} {H n : Nat}

private theorem equal_counts (s : State) (X Y : Int) (n : Nat) :
    (StripFour.word X Y s n).length = (word X Y s n).length := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [StripFour.word,word]
    split <;> simp only [List.length_cons,ih]

private def stairs (h : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => stairs h k + min (k+1) (h-k)

private theorem shift (h k : Nat) (hk : k≤h) :
    stairs (h+2) (k+1) = stairs h k + (k+1) := by
  induction k with
  | zero => simp [stairs]
  | succ k ih =>
    rw [stairs,ih (by omega),stairs]
    omega

private theorem staircase (h : Nat) :
    stairs h h = (h+1)*(h+1)/4 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      cases h with
      | zero => rfl
      | succ h =>
        rw [stairs,shift h h (by omega),ih h (by omega)]
        simp only [Nat.mul_succ,Nat.succ_mul]
        omega

private theorem below_stairs (hb : Band X s n)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int))
    (k : Nat) (hk : k≤H) :
    StripFour.traffic X B s n k ≤ 12 * stairs H k + 2*k := by
  induction k with
  | zero => simp [StripFour.traffic,stairs]
  | succ k ih =>
    have hl := ih (by omega)
    have hu := crossings (Y:=B+(k:Int)+1) (L:=k+1) (U:=H-k) hb (by
      intro i hi
      have := hr i hi
      omega)
    rw [StripFour.traffic,equal_counts,stairs]
    omega

theorem traffic_bound (hb : Band X s n)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    StripFour.traffic X B s n H ≤ 12 * ((H+1)*(H+1)/4) + 2*H := by
  rw [←staircase]
  exact below_stairs hb hr H (by omega)

/-- H is the vertical span, n the number of moves. -/
theorem rectangle_moves (hb : Band X s n)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    n ≤ 24 * ((H+1)*(H+1)/4) + 4*H + 1 := by
  have ht := traffic_bound hb hr
  have hc := StripFour.time_of_traffic X hr
  split at hc <;> omega

/-- H is now the number of rows; n counts consecutive positions. -/
theorem rectangle (hH : 0<H)
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4)
    (hr : ∀ i, i<n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) :
    n+2 ≤ 24*(H*H/4) + 4*H := by
  cases n with
  | zero => omega
  | succ n =>
    have he := rectangle_moves (s:=s) (X:=X) (B:=B) (H:=H-1) (n:=n)
      (fun i hi => hb i (by omega))
      (fun i hi => by have := hr i (by omega); omega)
    rw [Nat.sub_add_cancel hH] at he
    omega

theorem escape (s : State) (X B : Int) (H : Nat) (hH : 0<H) :
    ∃ i, i≤24*(H*H/4)+4*H-2 ∧
      ((run s i).pos.1<X ∨ X+4<(run s i).pos.1 ∨
        (run s i).pos.2<B ∨ B+(H:Int)≤(run s i).pos.2) := by
  let N := 24*(H*H/4)+4*H-2
  by_cases h : ∀ i, i<N+1 →
      X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4 ∧
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)
  · have he := rectangle (s:=s) (X:=X) (B:=B) (n:=N+1) hH
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
    unfold N at he
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripFive
