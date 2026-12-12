import MotifHistory

/-!
# Integral certificate for the motif potential

For distance d≥0 from a chosen cut, pay weight(d) at a projected bend
and receive it at a straight phase. Each unit of inward flux through
the cut consumes one extra unit. The same local inequality works at
all distances: after eight base cases both sides satisfy a common
nonnegative recurrence, up to cancelling affine constants.
-/

namespace LangtonsAnt.S120.Motif

def weight : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 13
  | k+5 => 3 * weight (k+3) + 2 * weight k

/-- The numbers are integral potential values, not assumptions about
which paths exist. Their required inequalities are checked below. -/
def seed : Nat → Nat → Int
  | 0, k => [-2, -5, -10, -17, -30, -53, -98][k]?.getD 0
  | 1, k => [-2, -5, -6, -13, -18, -41, -62][k]?.getD 0
  | 2, k => [-2, -5, -6, -9, -18, -33, -62][k]?.getD 0
  | 3, k => [-2, -5, -6, -9, -14, -29, -50][k]?.getD 0
  | 4, k => [-2, -1, -2, -5, -10, -17, -30][k]?.getD 0
  | 5, k => [-2, -1, -2, -1, -6, -5, -18][k]?.getD 0
  | 6, k => [-2, -1, 2, -1, 2, -5, 6][k]?.getD 0
  | 7, k => [-2, -1, 2, 3, 6, 7, 18][k]?.getD 0
  | 8, k => [0, -3, -8, -11, -20, -31, -64][k]?.getD 0
  | 9, k => [0, -3, -4, -7, -8, -19, -28][k]?.getD 0
  | 10, k => [0, -3, -4, -3, -8, -11, -28][k]?.getD 0
  | 11, k => [0, -3, -4, -3, -4, -7, -16][k]?.getD 0
  | 12, k => [0, 1, 0, -3, -4, -7, -8][k]?.getD 0
  | 13, k => [0, 1, 0, 1, 0, 5, 4][k]?.getD 0
  | 14, k => [0, 1, 0, 1, 4, 5, 12][k]?.getD 0
  | 15, k => [0, 1, 0, 1, 4, 9, 16][k]?.getD 0
  | 16, k => [0, 1, 0, 5, 4, 17, 16][k]?.getD 0
  | 17, k => [0, 1, 4, 5, 8, 13, 28][k]?.getD 0
  | 18, k => [0, 1, 4, 5, 12, 17, 40][k]?.getD 0
  | 19, k => [0, 1, 4, 9, 12, 25, 40][k]?.getD 0
  | 20, k => [0, 1, 4, 9, 16, 29, 52][k]?.getD 0
  | 21, k => [2, 3, 2, 3, 6, 15, 26][k]?.getD 0
  | 22, k => [2, 3, 6, 7, 18, 27, 62][k]?.getD 0
  | 23, k => [2, 3, 10, 11, 30, 39, 98][k]?.getD 0
  | 24, k => [2, 7, 10, 19, 30, 63, 106][k]?.getD 0
  | _, _ => 0

def potential (s : Nat) : Nat → Int
  | 0 => seed s 0
  | 1 => seed s 1
  | 2 => seed s 2
  | 3 => seed s 3
  | 4 => seed s 4
  | 5 => seed s 5
  | 6 => seed s 6
  | k+7 => 3 * potential s (k+5) + 2 * potential s (k+2) + 2

def payment (u v : Bool) (d : Nat) : Int := if u = v then -↑(weight d) else ↑(weight d)

def nextValue (b : Nat) (v : Bool) (d : Nat) : Int :=
  if v then (if d = 0 then 0 else potential b (d-1)) else potential b (d+1)

def toll (v : Bool) (d : Nat) : Int := if v && (d == 0) then 1 else 0

def holds (a b : Nat) (u v : Bool) (d : Nat) : Prop :=
  potential a d + toll v d ≤ payment u v d + nextValue b v d

def base (a b : Nat) (u v : Bool) : Bool :=
  (v || decide (0 ≤ potential b 0)) && (List.range 8).all (fun d =>
    decide (potential a d + toll v d ≤ payment u v d + nextValue b v d))

theorem entry (a b : Nat) (u : Bool) (hb : base a b u false = true) :
    0 ≤ potential b 0 := by
  have h := (Bool.and_eq_true_iff.mp hb).1
  simpa using h

theorem value_step (b : Nat) (v : Bool) (k : Nat) :
    nextValue b v (k+8) = 3 * nextValue b v (k+6) + 2 * nextValue b v (k+3) + 2 := by
  cases v
  · exact potential.eq_8 b (k+2)
  · simp only [nextValue, ite_true, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ite_false]
    rw [show k+8-1 = k+7 by omega, show k+6-1 = k+5 by omega, show k+3-1 = k+2 by omega,
        potential]

theorem payment_step (u v : Bool) (k : Nat) :
    payment u v (k+8) = 3 * payment u v (k+6) + 2 * payment u v (k+3) := by
  unfold payment
  have he : weight (k+8) = 3 * weight (k+6) + 2 * weight (k+3) := weight.eq_6 (k+3)
  rw [he]
  split <;> omega

theorem holds_all {a b : Nat} {u v : Bool} (hb : base a b u v = true) (d : Nat) :
    holds a b u v d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd : d < 8
    · unfold holds
      exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hb).2
        d (List.mem_range.mpr hd))
    obtain ⟨k, rfl⟩ : ∃ k, d = k+8 := ⟨d-8, by omega⟩
    have ha := ih (k+6) (by omega)
    have hc := ih (k+3) (by omega)
    have ht : ∀ n : Nat, 0 < n → toll v n = 0 := by
      intro n hn
      simp [toll, Nat.ne_of_gt hn]
    unfold holds at ha hc ⊢
    rw [ht _ (by omega)] at ha hc
    have hp : potential a (k+8) = 3*potential a (k+6) + 2*potential a (k+3) + 2 :=
      potential.eq_8 a (k+1)
    rw [ht _ (by omega), hp, value_step, payment_step]
    omega

end LangtonsAnt.S120.Motif
