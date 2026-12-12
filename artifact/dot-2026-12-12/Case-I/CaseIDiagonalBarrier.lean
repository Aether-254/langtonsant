import PeriodicWordRealizationTrace
import Init.Data.Int.Gcd

/-!
# A diagonal barrier for oblique repeated words

Write d = M - a*x - b*y for depth below a fixed ceiling, z = -x-y
for descent, and t = a-b > 0. At every odd descent k = 2*i+1 we have
d - (a+b) ≡ M-a + 2*b*i (mod t). Call its least nonnegative residue r.
If the depth window ends at C = a + 2*b + r - 1, it is impossible
to pass that diagonal: a first westward arrival from depth ≥ b
has depth ≥ a+b+r, leaving no room for the next southward step.
The invariant below includes the return by a northward step, to deal
with repeated visits to the same diagonal. It needs no reachability
tables, classification by slope, or check on the word's read colors.

The underlying walk starts facing north at the origin as in wordTrace.
The bound is on the width of a containing level window, NOT on its
optimality for actual ant words, and not a highway-existence claim.
-/

namespace LangtonsAnt.CaseIDiagonalBarrier

def descent (p : Point) : Int := -p.1 - p.2

def depth (a b M : Int) (p : Point) : Int := M - (a*p.1 + b*p.2)

def fence (k C b z d : Int) (horizontal : Bool) : Prop :=
  if horizontal then z % 2 = 1 ∧ z ≤ k ∧ (z = k → C-b < d)
  else z % 2 = 0 ∧ z < k ∧ (z = k-1 → b ≤ d)

theorem fence_step {a b M k C : Int} {p : Point} {dir : Direction} {c : Bool}
    (hk : k % 2 = 1) (hC : 3*b ≤ C)
    (hlo : 0 ≤ depth a b M p)
    (hhi : depth a b M (move p (turn c dir)) ≤ C)
    (hs : fence k C b (descent p) (depth a b M p) dir.horizontal)
    (gate : ∀ q : Point, descent q = k → a+b ≤ depth a b M q → C-b < depth a b M q) :
    fence k C b (descent (move p (turn c dir))) (depth a b M (move p (turn c dir)))
      (turn c dir).horizontal := by
  specialize gate (move p (turn c dir))
  cases dir <;> cases c <;>
    simp [fence, descent, depth, turn, Direction.left, Direction.right,
      Direction.horizontal, move, Int.mul_add, Int.mul_sub] at hlo hhi hs gate ⊢ <;> omega

theorem residue_eq {a b M i : Int} {p : Point} (hz : descent p = 2*i+1) :
    (depth a b M p - (a+b)) % (a-b) = (M-a+2*b*i) % (a-b) := by
  have hy : p.2 = -(2*i+1) - p.1 := by unfold descent at hz; omega
  have h : depth a b M p - (a+b) = M-a+2*b*i - (a-b)*p.1 := by
    rw [depth, hy]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_add, Int.mul_one,
      ← Int.mul_assoc, Int.mul_comm b 2]
    omega
  rw [h, Int.sub_mul_emod_self_left]

theorem depth_gate {a b M i r : Int} (ht : b < a) (hr : (M-a+2*b*i) % (a-b) = r)
    (q : Point) (hz : descent q = 2*i+1) (hdeep : a+b ≤ depth a b M q) :
    a+2*b+r-1-b < depth a b M q := by
  have he := (residue_eq (a := a) (b := b) (M := M) hz).trans hr
  have heq := Int.emod_add_mul_ediv (depth a b M q - (a+b)) (a-b)
  have hnonneg := Int.mul_nonneg (show 0 ≤ a-b by omega)
    (Int.ediv_nonneg (show 0 ≤ depth a b M q - (a+b) by omega) (show 0 ≤ a-b by omega))
  omega

/-- The barrier applies to an arbitrary walk in the given window,
without any periodicity or consistent-word hypotheses. -/
theorem diagonal_barrier {a b M i r : Int} (ht : b < a) (hi : 1 ≤ i)
    (hr : (M-a+2*b*i) % (a-b) = r)
    {u : Nat → Bool}
    (hlo : ∀ n, 0 ≤ depth a b M (wordPos u n))
    (hhi : ∀ n, depth a b M (wordPos u n) ≤ a+2*b+r-1) :
    ∀ n, descent (wordPos u n) ≤ 2*i+1 := by
  have hn := Int.emod_nonneg (M-a+2*b*i) (show a-b ≠ 0 by omega)
  have hinv : ∀ n, fence (2*i+1) (a+2*b+r-1) b
      (descent (wordPos u n)) (depth a b M (wordPos u n)) (wordTrace u n).2.horizontal := by
    intro n
    induction n with
    | zero =>
      simp [wordPos, wordTrace, fence, descent, Direction.horizontal]
      omega
    | succ n ih =>
      exact fence_step (dir := (wordTrace u n).2) (c := u n)
        (by omega) (by omega) (hlo n) (hhi (n+1)) ih (depth_gate ht hr)
  intro n
  have h := hinv n
  unfold fence at h
  split at h <;> omega

/-- Every positive index gives a lower bound. -/
theorem residue_bound {a b M H i : Int} (ht : b < a) (hi : 1 ≤ i)
    {u : Nat → Bool}
    (hlo : ∀ n, 0 ≤ depth a b M (wordPos u n))
    (hhi : ∀ n, depth a b M (wordPos u n) ≤ H)
    (hdesc : ∀ k : Int, ∃ n, k < descent (wordPos u n)) :
    a+2*b+(M-a+2*b*i) % (a-b) ≤ H := by
  by_cases h : a+2*b+(M-a+2*b*i) % (a-b) ≤ H
  · exact h
  obtain ⟨n,hn⟩ := hdesc (2*i+1)
  have hx := diagonal_barrier ht hi rfl hlo (fun j => by have := hhi j; omega) n
  omega

/-- Elementary Bézout identity, as in the repository's
Structural40Coprime2a.bezout_nat. Kept here to avoid the separate
artifact import chain. -/
theorem bezout_nat (a b : Nat) :
    ∃ x y : Int, (a : Int)*x + (b : Int)*y = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b; exact ⟨1, 0, by simp⟩
    obtain ⟨x, y, hxy⟩ := ih (a % b) (Nat.mod_lt a (by omega)) b
    refine ⟨y, x - (a / b : Nat)*y, ?_⟩
    have he : (a : Int) = (a % b : Nat) + (b : Int)*(a / b : Nat) := by
      exact_mod_cast (Nat.mod_add_div a b).symm
    have hg : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
    rw [hg]
    rw [he, Int.add_mul, Int.mul_sub]
    rw [Int.mul_assoc]
    omega

/-- A constructive index attaining the largest residue of this coset.
All integer remainders here are Euclidean. -/
theorem high_residue {c t : Int} (hc : 0 ≤ c) (ht : 0 < t) (x : Int) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ t ∧
      (x+c*i) % t = t - (Int.gcd c t : Int) + x % (Int.gcd c t : Int) := by
  let g : Int := Int.gcd c t
  have hg0 : 0 < g := by
    have hp := Int.gcd_pos_of_ne_zero_right c (show t ≠ 0 by omega)
    unfold g; omega
  have hgt : g ≤ t := Int.le_of_dvd ht (Int.gcd_dvd_right c t)
  obtain ⟨m,n,hm⟩ := bezout_nat c.natAbs t.natAbs
  rw [← Int.eq_natAbs_of_nonneg hc, ← Int.eq_natAbs_of_nonneg (show 0 ≤ t by omega)] at hm
  change c*m + t*n = g at hm
  let d := x / g + 1
  let i := t - (m*d)%t
  have hmi := Int.emod_nonneg (m*d) (show t ≠ 0 by omega)
  have hmt := Int.emod_lt_of_pos (m*d) ht
  refine ⟨i, by unfold i; omega, by unfold i; omega, ?_⟩
  have hq : i = t - m*d + t*((m*d)/t) := by
    unfold i
    have := Int.emod_add_mul_ediv (m*d) t
    omega
  have hg : g*d = x - x%g + g := by
    unfold d
    rw [Int.mul_add, Int.mul_one]
    have := Int.emod_add_mul_ediv x g
    omega
  have he : x + c*i = t - g + x%g + t*(c + c*((m*d)/t) + n*d - 1) := by
    have hmg := congrArg (fun w => w*d) hm
    change (c*m+t*n)*d = g*d at hmg
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, hg] at hmg
    rw [hq, Int.mul_add, Int.mul_sub, Int.mul_comm c t, Int.mul_left_comm c t,
      Int.mul_sub t _ 1, Int.mul_one, Int.mul_add t _ (n*d), Int.mul_add t c _]
    omega
  have h0 := Int.emod_nonneg x (show g ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x hg0
  rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- No assumption of coprimality or of board consistency. The coset
correction also accounts for a ceiling not attained by the walk. -/
theorem walk_depth_bound {a b M H : Int} (hb : 0 ≤ b) (ht : b < a)
    {u : Nat → Bool}
    (hlo : ∀ n, 0 ≤ depth a b M (wordPos u n))
    (hhi : ∀ n, depth a b M (wordPos u n) ≤ H)
    (hdesc : ∀ k : Int, ∃ n, k < descent (wordPos u n)) :
    2*a+b-(Int.gcd (2*b) (a-b) : Int)+(M-a)%(Int.gcd (2*b) (a-b) : Int) ≤ H := by
  obtain ⟨i,hi,_,he⟩ := high_residue (show 0 ≤ 2*b by omega) (show 0 < a-b by omega) (M-a)
  have h := residue_bound ht hi hlo hhi hdesc
  omega

theorem repeated_descent {a b : Int} (ht : b < a)
    {P : Nat} {w : Nat → Bool} (hdir : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b,-a)) :
    ∀ k : Int, ∃ n, k < descent (wordPos (repeatWord P w) n) := by
  intro k
  let j := k.toNat + 1
  refine ⟨P*j+0, ?_⟩
  rw [repeatWord_pos_blocks hdir, hdrift]
  have hpos : 0 ≤ (j : Int) := by omega
  have hj : k < (j : Int) := by unfold j; omega
  have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) hpos
  rw [Int.mul_one, Int.mul_sub] at hh
  simp [descent, addPoint, wordPos, wordTrace, scalePoint, Int.mul_neg]
  omega

/-- Applies directly to a direction-closing finite word with drift (b,-a).
In particular, a consistent word supplies hdir via its first projection. -/
theorem repeated_depth_bound {a b M H : Int} (hb : 0 ≤ b) (ht : b < a)
    {P : Nat} {w : Nat → Bool} (hdir : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b,-a))
    (hmax : ∀ n, a*(wordPos (repeatWord P w) n).1 + b*(wordPos (repeatWord P w) n).2 ≤ M)
    (hmin : ∀ n, M-H ≤ a*(wordPos (repeatWord P w) n).1 + b*(wordPos (repeatWord P w) n).2) :
    2*a+b-(Int.gcd (2*b) (a-b) : Int) ≤ H := by
  have h := walk_depth_bound (M := M) (H := H) hb ht
    (fun n => by unfold depth; have := hmax n; omega)
    (fun n => by unfold depth; have := hmin n; omega) (repeated_descent ht hdir hdrift)
  have hg := Int.gcd_pos_of_ne_zero_right (2*b) (show a-b ≠ 0 by omega)
  have hp := Int.emod_nonneg (M-a) (show (Int.gcd (2*b) (a-b) : Int) ≠ 0 by omega)
  omega

/-- The level is periodic even though the position translates. -/
theorem repeat_level {a b : Int} {P : Nat} {w : Nat → Bool} (hp : 0 < P)
    (hdir : (wordTrace w P).2 = .north) (hdrift : wordDrift P w = (b,-a)) (n : Nat) :
    a*(wordPos (repeatWord P w) n).1 + b*(wordPos (repeatWord P w) n).2 =
    a*(wordPos w (n%P)).1 + b*(wordPos w (n%P)).2 := by
  rw [repeatWord_position hdir, hdrift]
  have hph : wordPos (repeatWord P w) (n%P) = wordPos w (n%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt (Nat.mod_lt n hp)))
  rw [hph]
  simp only [addPoint, scalePoint, Int.mul_add, Int.mul_neg,
    Int.mul_left_comm a (↑(n/P) : Int), Int.mul_left_comm b (↑(n/P) : Int), Int.mul_comm b a]
  omega

/-- A window over a *single* period suffices. -/
theorem period_depth_bound {a b M H : Int} (hb : 0 ≤ b) (ht : b < a)
    {P : Nat} {w : Nat → Bool} (hdir : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (b,-a))
    (hmax : ∀ n, n < P → a*(wordPos w n).1 + b*(wordPos w n).2 ≤ M)
    (hmin : ∀ n, n < P → M-H ≤ a*(wordPos w n).1 + b*(wordPos w n).2) :
    2*a+b-(Int.gcd (2*b) (a-b) : Int) ≤ H := by
  have hp : 0 < P := by
    by_cases he : P = 0
    · subst P
      have hb0 := congrArg Prod.fst hdrift
      have ha0 := congrArg Prod.snd hdrift
      change (0 : Int) = b at hb0
      change (0 : Int) = -a at ha0
      omega
    · omega
  exact repeated_depth_bound hb ht hdir hdrift
    (fun n => by rw [repeat_level hp hdir hdrift]; exact hmax _ (Nat.mod_lt n hp))
    (fun n => by rw [repeat_level hp hdir hdrift]; exact hmin _ (Nat.mod_lt n hp))

/-- Coprime slopes: the diagonal obstruction loses at most two units. -/
theorem coprime_gap {a b : Int} (hb : 0 ≤ b) (ht : b < a) (hcop : Int.gcd a b = 1) :
    (Int.gcd (2*b) (a-b) : Int) ≤ 2 := by
  let g : Int := Int.gcd (2*b) (a-b)
  have hgb : g ∣ 2*b := Int.gcd_dvd_left _ _
  have hgt : g ∣ a-b := Int.gcd_dvd_right _ _
  have hga : g ∣ 2*a := by
    rw [show 2*a = 2*(a-b)+2*b by omega]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hgt) hgb
  obtain ⟨m,n,hm⟩ := bezout_nat a.natAbs b.natAbs
  rw [← Int.eq_natAbs_of_nonneg (show 0 ≤ a by omega), ← Int.eq_natAbs_of_nonneg hb] at hm
  change a*m+b*n = (Int.gcd a b : Int) at hm
  rw [hcop] at hm
  have hg2 : g ∣ 2 := by
    have hse : 2*a*m+2*b*n = 2 := by rw [Int.mul_assoc, Int.mul_assoc]; omega
    rw [← hse]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left hga) (Int.dvd_mul_of_dvd_left hgb)
  exact Int.le_of_dvd (by decide) hg2

/-- All ladder slopes b = n*t-1, a = b+t, not just the previously tabulated q. -/
theorem ladder_gap (n t : Int) :
    (Int.gcd (2*(n*t-1)) ((n*t-1+t)-(n*t-1)) : Int) ≤ 2 := by
  rw [show n*t-1+t-(n*t-1) = t by omega]
  let g : Int := Int.gcd (2*(n*t-1)) t
  have hgb : g ∣ 2*(n*t-1) := Int.gcd_dvd_left _ _
  have hgt : g ∣ t := Int.gcd_dvd_right _ _
  have hgm : g ∣ 2*(n*t) := Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hgt)
  have hg2 : g ∣ 2 := by
    rw [show (2 : Int) = 2*(n*t)-2*(n*t-1) by omega]
    exact Int.dvd_sub hgm hgb
  exact Int.le_of_dvd (by decide) hg2

theorem ladder_depth_bound {n t M H : Int} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {P : Nat} {w : Nat → Bool} (hdir : (wordTrace w P).2 = .north)
    (hdrift : wordDrift P w = (n*t-1,-(n*t-1+t)))
    (hmax : ∀ j, j < P → (n*t-1+t)*(wordPos w j).1 + (n*t-1)*(wordPos w j).2 ≤ M)
    (hmin : ∀ j, j < P → M-H ≤ (n*t-1+t)*(wordPos w j).1 + (n*t-1)*(wordPos w j).2) :
    3*(n*t)+2*t-5 ≤ H := by
  have hnt := Int.mul_pos (show 0 < n by omega) (show 0 < t by omega)
  have hw := period_depth_bound (show 0 ≤ n*t-1 by omega)
    (show n*t-1 < n*t-1+t by omega) hdir hdrift hmax hmin
  have hg := ladder_gap n t
  omega

/-- Family 18 (q=8) in the original six-hypothesis form.
Uses no candidate table and no point-potential assumption. -/
theorem caseI110_q8_full_linear_excess {t : Int} {P : Nat} {w : Nat → Bool} {M H : Int}
    (ht : 4 ≤ t) (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (9*t-1,-(10*t-1)))
    (_hMex : ∃ i, i < P ∧ (10*t-1)*(wordPos w i).1 + (9*t-1)*(wordPos w i).2 = M)
    (hmaxP : ∀ j, j < P → (10*t-1)*(wordPos w j).1 + (9*t-1)*(wordPos w j).2 ≤ M)
    (hH : ∀ m, M-H ≤ (10*t-1)*(wordPos (repeatWord P w) m).1 +
      (9*t-1)*(wordPos (repeatWord P w) m).2) :
    28*t-4+2*((t-1)/2) ≤ H := by
  have hw : 3*(9*t)+2*t-5 ≤ H := by
    have he : 9*t-1+t = 10*t-1 := by omega
    apply ladder_depth_bound (n := 9) (t := t) (M := M) (by decide) (by omega) h.1
    · rw [he]; exact hdrift
    · rw [he]; exact hmaxP
    · rw [he]
      intro j hj
      have hpos : wordPos (repeatWord P w) j = wordPos w j :=
        congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hj))
      rw [← hpos]
      exact hH j
  omega

#print axioms fence_step
#print axioms residue_eq
#print axioms depth_gate
#print axioms diagonal_barrier
#print axioms residue_bound
#print axioms bezout_nat
#print axioms high_residue
#print axioms walk_depth_bound
#print axioms repeated_descent
#print axioms repeated_depth_bound
#print axioms repeat_level
#print axioms period_depth_bound
#print axioms coprime_gap
#print axioms ladder_gap
#print axioms ladder_depth_bound
#print axioms caseI110_q8_full_linear_excess

end LangtonsAnt.CaseIDiagonalBarrier
