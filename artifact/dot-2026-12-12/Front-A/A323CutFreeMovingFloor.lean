import A322CutFreeSharpWindows

/-!
# A subexponential-loss floor even for a moving cutoff

This is not another fixed-width plateau. In the uniform A219/A296 transport,
a simple stopped walk on the even-index bits supplies
`2^L ≤ max 1 (L/2) * |cutFree n L|` **for all n and L simultaneously**.
A first column chooses an orientation. Its oriented height is one; bets on
subsequent columns stop when it reaches zero. The capital is fair and never
exceeds the number of complete columns. Positive capital precludes a match
at any gate, however many gates are tested.

This statement is about word-to-block combinatorics, not about ant trajectories.
-/

namespace LangtonsAnt.A323

open A219 LangtonsAnt.A321 LangtonsAnt.A322

/-- Bet one unit per full column on its first bit, stopping at zero. -/
def capital (s : Bool) : Nat → List Bool → Nat
  | a, [] => a
  | a, [_] => a
  | 0, _ :: _ :: _ => 0
  | a+1, b :: _ :: w => capital s (if b = s then a+2 else a) w

/-- The first complete column chooses the winning orientation. -/
def stake : List Bool → Nat
  | [] => 1
  | [_] => 1
  | b :: _ :: w => capital b 1 w

theorem capital_zero (s : Bool) (w : List Bool) : capital s 0 w = 0 := by
  match w with
  | [] | [_] | _ :: _ :: _ => rfl

theorem capital_bound (s : Bool) (a : Nat) (w : List Bool) :
    capital s a w ≤ a + w.length / 2 := by
  match w with
  | [] | [_] => simp [capital]
  | b :: c :: ws =>
    cases a with
    | zero => simp [capital]
    | succ a =>
      rw [capital, List.length_cons, List.length_cons]
      have ih := capital_bound s (if b = s then a+2 else a) ws
      by_cases h : b = s <;> simp [h] at ih ⊢ <;> omega

theorem stake_bound (w : List Bool) : stake w ≤ max 1 (w.length/2) := by
  match w with
  | [] | [_] => simp [stake]
  | b :: _ :: ws =>
    have h := capital_bound b 1 ws
    rw [stake, List.length_cons, List.length_cons]
    omega

/-- Every complete prefix has strictly positive oriented height on a
solvent path. Absolute-value reflection is *not* allowed after ruin. -/
theorem solvent_prefix (s : Bool) (k a : Nat) (w : List Bool) (hk : 2*k ≤ w.length)
    (hp : 0 < capital s a w) :
    0 < (a : Int) + (if s then height ((rows w).ev.take k)
                      else -height ((rows w).ev.take k)) := by
  induction k generalizing a w with
  | zero =>
    cases a with
    | zero => simp [capital_zero] at hp
    | succ a => simp [height, cnt]
  | succ k ih =>
    match w with
    | [] => simp at hk
    | [_] => simp at hk; omega
    | b :: c :: ws =>
      cases a with
      | zero => simp [capital_zero] at hp
      | succ a =>
        simp only [List.length_cons] at hk
        rw [capital] at hp
        have hi := ih (if b = s then a+2 else a) ws (by omega) hp
        cases s <;> cases b <;>
          simp [height, rows, cnt] at hi ⊢ <;> omega

theorem solvent_no_hit (k : Nat) (w : List Bool) (hp : 0 < stake w) :
    hit (k+1) w = false := by
  by_cases hk : w.length < 2*(k+1)
  · exact hit_short _ _ hk
  match w with
  | [] => simp at hk
  | [_] => simp at hk; omega
  | b :: c :: ws =>
    rw [stake] at hp
    simp only [List.length_cons] at hk
    have h := solvent_prefix b k 1 ws (by omega) hp
    have he := (row_lengths ws).1
    have hlt : ((rows ws).ev.take k).length = k := List.length_take_of_le (by omega)
    cases e : hit (k+1) (b :: c :: ws) with
    | false => rfl
    | true =>
      have hc := (height_pair_of_hit _ _ e).1
      cases b <;> simp only [rows, List.take_succ_cons, cnt, height, hlt,
        ↓reduceIte, Bool.false_eq_true] at h hc <;> omega

theorem solvent_safe (m : Nat) (w : List Bool) (hp : 0 < stake w) : safe m w = true := by
  induction m with
  | zero => rfl
  | succ m ih => rw [safe, ih, solvent_no_hit _ _ hp]; rfl

theorem capital_fair (s : Bool) (L a : Nat) :
    mass L (capital s a) = 2^L * a := by
  match L with
  | 0 => simp [mass, capital]
  | 1 => simp [mass, capital]; omega
  | L+2 =>
    cases a with
    | zero => simp [show capital s 0 = fun _ => 0 from funext (capital_zero s), mass_const]
    | succ a =>
      have hi (x : Nat) := capital_fair s L x
      cases s <;> simp only [mass, capital, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hi, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_two, Nat.add_mul] <;> omega

theorem stake_fair (L : Nat) : mass L stake = 2^L := by
  match L with
  | 0 => rfl
  | 1 => rfl
  | L+2 =>
    simp only [mass, stake, capital_fair, Nat.mul_one, Nat.pow_succ]
    omega

theorem mass_mono (L : Nat) {f g : List Bool → Nat}
    (h : ∀ w, w.length = L → f w ≤ g w) : mass L f ≤ mass L g := by
  induction L generalizing f g with
  | zero => exact h [] rfl
  | succ L ih =>
    rw [mass, mass]
    apply Nat.add_le_add
    · apply ih; intro w hw; exact h (false :: w) (by simp [hw])
    · apply ih; intro w hw; exact h (true :: w) (by simp [hw])

/-- The total loss can never be more than a polynomial factor, *uniformly*
in the number of gates. In particular taking n=L or n much larger does not help. -/
theorem moving_floor (n L : Nat) :
    2^L ≤ max 1 (L/2) * (cutFreeList n L).length := by
  rw [cutFreeList_eq_free, Nat.mul_comm, ← stake_fair L]
  unfold free census
  rw [← mass_mul]
  apply mass_mono
  intro w hw
  by_cases hp : 0 < stake w
  · rw [solvent_safe (n-1) w hp, show bit (true && true) = 1 by rfl, Nat.one_mul, ← hw]
    exact stake_bound w
  · omega

/-- The linear binomial term alone suffices on each half of the word. -/
theorem binomial_step (a k : Nat) : (k+1) * a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (k+1+1) * a^(k+1) = ((k+1)*a^k)*a + a^(k+1) := by
        rw [Nat.succ_mul (k+1), Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (a+1)^(k+1)*a + (a+1)^(k+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [Nat.pow_succ (a+1) (k+1), Nat.mul_succ]

theorem ratio_even (a k : Nat) (hk : a*a < k) :
    k * a^(2*k) < (a+1)^(2*k) := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases ha : a = 0
    · subst a
      simp
    have hq := Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < k+1)
    have hp : 0 < a^k * a^k := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc
      (k+1) * a^(2*(k+1)) = ((k+1)*(a*a)) * (a^k * a^k) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.pow_succ]
        ac_rfl
      _ < ((k+1)*(k+1)) * (a^k * a^k) := Nat.mul_lt_mul_of_pos_right hq hp
      _ = ((k+1)*a^k) * ((k+1)*a^k) := by ac_rfl
      _ ≤ (a+1)^(k+1) * (a+1)^(k+1) := Nat.mul_le_mul (binomial_step a k) (binomial_step a k)
      _ = _ := by rw [Nat.two_mul, Nat.pow_add (a+1) (k+1) (k+1)]

theorem ratio_guard (a L : Nat) (h : a*a < L/2) :
    max 1 (L/2) * a^L < (a+1)^L := by
  let m := L/2
  have he := ratio_even a m h
  rw [Nat.max_eq_right (by omega : 1 ≤ L/2)]
  change m * a^L < (a+1)^L
  by_cases hl : L = 2*m
  · rw [hl]; exact he
  · have hl' : L = 2*m + 1 := by unfold m at *; omega
    calc
      m * a^L = (m * a^(2*m)) * a := by rw [hl', Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (m * a^(2*m)) * (a+1) := Nat.mul_le_mul_left _ (by omega)
      _ < (a+1)^(2*m) * (a+1) := Nat.mul_lt_mul_of_pos_right he (by omega)
      _ = (a+1)^L := by rw [hl', Nat.pow_succ]

/-- Every rational rate a/b < 2 fails at every L ≥ 2(a²+1) simultaneously
for every cutoff. This is stronger than refuting a rate at one fixed n. -/
theorem moving_strict (a b n L : Nat) (hr : a < 2*b) (hl : 2*(a*a+1) ≤ L) :
    a^L < (cutFreeList n L).length * b^L := by
  have cancel (K x y : Nat) (hk : K*x < K*y) : x < y := by
    by_cases h : y ≤ x
    · exact False.elim ((Nat.not_le_of_gt hk) (Nat.mul_le_mul_left K h))
    · omega
  apply cancel (max 1 (L/2))
  calc
    max 1 (L/2) * a^L < (a+1)^L := ratio_guard a L (by omega)
    _ ≤ (2*b)^L := Nat.pow_le_pow_left hr L
    _ = 2^L * b^L := Nat.mul_pow _ _ _
    _ ≤ (max 1 (L/2) * (cutFreeList n L).length) * b^L :=
      Nat.mul_le_mul_right _ (moving_floor n L)
    _ = _ := Nat.mul_assoc _ _ _

/-- No choice of n(L), even adversarially, rescues an eventual sub-2 rate. -/
theorem no_moving_rate (n : Nat → Nat) :
    ¬ ∃ a b T : Nat, 0 < b ∧ a < 2*b ∧
      ∀ L ≥ T, (cutFreeList (n L) L).length * b^L ≤ a^L := by
  rintro ⟨a, b, T, _, hr, h⟩
  let L := max T (2*(a*a+1))
  exact (Nat.not_le_of_gt (moving_strict a b (n L) L hr (Nat.le_max_right _ _)))
    (h L (Nat.le_max_left _ _))

#print axioms capital_zero
#print axioms capital_bound
#print axioms stake_bound
#print axioms solvent_prefix
#print axioms solvent_no_hit
#print axioms solvent_safe
#print axioms capital_fair
#print axioms stake_fair
#print axioms mass_mono
#print axioms moving_floor
#print axioms binomial_step
#print axioms ratio_even
#print axioms ratio_guard
#print axioms moving_strict
#print axioms no_moving_rate

end LangtonsAnt.A323
