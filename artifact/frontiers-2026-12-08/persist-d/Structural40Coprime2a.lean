import Structural39Universal2a
import Init.Data.Int.Gcd

set_option linter.unusedVariables false

namespace LangtonsAnt.Structural40Coprime2a

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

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

theorem bezout_positive {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : Int.gcd a b = 1) : ∃ k j : Int, a*k + b*j = 1 := by
  obtain ⟨k, j, hk⟩ := bezout_nat a.natAbs b.natAbs
  have hea : (a.natAbs : Int) = a := (Int.eq_natAbs_of_nonneg ha).symm
  have heb : (b.natAbs : Int) = b := (Int.eq_natAbs_of_nonneg hb).symm
  change ∃ k j : Int, a*k + b*j = 1
  refine ⟨k, j, ?_⟩
  rw [hea, heb] at hk
  change a*k + b*j = (Int.gcd a b : Int) at hk
  simpa [hg] using hk

def residueRank (k b t : Int) : Int := (-k*(t+1)) % b

theorem rank_short (k b t : Int) : residueRank k b (t+b) = residueRank k b t := by
  unfold residueRank
  have he : -k*(t+b+1) = -k*(t+1)+(-k)*b := by
    simp only [Int.mul_add]
    omega
  rw [he, Int.add_mul_emod_self_right]

theorem rank_long {a b k j t : Int} (hk : a*k+b*j = 1) :
    residueRank k b (t+a-b) = (residueRank k b t - 1) % b := by
  unfold residueRank
  have he : -k*(t+a-b+1) = (-k*(t+1)-1)+b*(j+k) := by
    simp only [Int.mul_add, Int.mul_sub, Int.neg_mul]
    rw [Int.mul_comm k a, Int.mul_comm k b]
    omega
  rw [he, Int.add_mul_emod_self_left]
  simp only [Int.sub_emod, Int.emod_emod]

theorem rank_positive {a b k j t : Int} (hk : a*k+b*j = 1)
    (hb : 0 < b) (ht : 0 ≤ t ∧ t ≤ b-2) : 0 < residueRank k b t := by
  have hr := Int.emod_nonneg (-k*(t+1)) (by omega : b ≠ 0)
  change 0 ≤ residueRank k b t at hr
  by_cases hz : residueRank k b t = 0
  · have hd : b ∣ -k*(t+1) := Int.dvd_of_emod_eq_zero hz
    have hd' : b ∣ a*(-k*(t+1)) := by
      obtain ⟨q, hq⟩ := hd
      exact ⟨a*q, by rw [hq]; simp only [Int.mul_left_comm]⟩
    have he : a*(-k*(t+1)) + (t+1) = b*(j*(t+1)) := by
      have hh := congrArg (fun z : Int => z*(t+1)) hk
      simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hh
      simp only [Int.neg_mul, Int.mul_neg]
      omega
    have hh : b ∣ a*(-k*(t+1)) + (t+1) := ⟨j*(t+1), he⟩
    have hdiv : b ∣ t+1 := (Int.dvd_add_right hd').mp hh
    have := Int.le_of_dvd (by omega : 0 < t+1) hdiv
    omega
  · omega

theorem explicit_potential {a b k j : Int} (hk : a*k+b*j = 1) (hb : 0 < b) :
    (∀ t, -residueRank k b (t+b) = -residueRank k b t) ∧
    (∀ t, 0 ≤ t → t ≤ b-2 →
      -residueRank k b (t+a-b) = -residueRank k b t+1) := by
  constructor
  · intro t; rw [rank_short]
  · intro t hlo hhi
    have hp := rank_positive hk hb ⟨hlo, hhi⟩
    have hlt := Int.emod_lt_of_pos (-k*(t+1)) hb
    change residueRank k b t < b at hlt
    rw [rank_long hk, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem coprime_potential_exists {a b : Int} (ha : 0 ≤ a) (hb : 0 < b)
    (hg : Int.gcd a b = 1) : ∃ f : Int → Int,
    (∀ t, f (t+b) = f t) ∧
    (∀ t, 0 ≤ t → t ≤ b-2 → f (t+a-b) = f t+1) := by
  obtain ⟨k, j, hk⟩ := bezout_positive ha (by omega) hg
  exact ⟨fun t => -residueRank k b t, explicit_potential hk hb⟩

/-- Coprimality quantizes every level-preserving displacement. -/
theorem drift_divisibility {a b x y : Int}
    (hg : Int.gcd a b = 1) (hz : a*x + b*y = 0) :
    b ∣ x ∧ a ∣ y := by
  have hx : b ∣ a*x := by
    refine ⟨-y, ?_⟩
    rw [Int.mul_neg]
    omega
  have hy : a ∣ b*y := by
    refine ⟨-x, ?_⟩
    rw [Int.mul_neg]
    omega
  have hba : Int.gcd b a = 1 := by rw [Int.gcd_comm]; exact hg
  constructor
  · have := (Int.dvd_gcd_mul_iff_dvd_mul).mpr hx
    simpa [hba] using this
  · have := (Int.dvd_gcd_mul_iff_dvd_mul).mpr hy
    simpa [hg] using this

/-- This is the precise arithmetic obligation for a bounded-displacement approach. -/
theorem zero_drift_of_small_horizontal {a b x y : Int}
    (hb : 0 < b) (ha : 0 < a) (hg : Int.gcd a b = 1)
    (hz : a*x + b*y = 0) (hsmall : -b < x ∧ x < b) :
    x = 0 ∧ y = 0 := by
  have hd := (drift_divisibility hg hz).1
  have hm : x % b = 0 := Int.emod_eq_zero_of_dvd hd
  have hx : x = 0 := by
    by_cases hp : 0 < x
    · have := Int.le_of_dvd hp hd; omega
    by_cases hn : x < 0
    · have := Int.le_of_dvd (b := -x) (by omega) (Int.dvd_neg.mpr hd)
      omega
    omega
  constructor
  · exact hx
  · rw [hx, Int.mul_zero, Int.zero_add] at hz
    exact (Int.mul_eq_zero.mp hz).resolve_left (by omega)

def horizontal : Direction → Prop
  | .east | .west => True
  | _ => False

/-- The level of the left endpoint of a horizontal edge. -/
def reduced (a : Int) (s : Int × Direction) : Int :=
  if s.2 = .east then s.1 - a else s.1

/-- The horizontal states that can actually follow a legal horizontal move. -/
def horizontalLegal (a H : Int) (s : Int × Direction) : Prop :=
  (s.2 = .east ∧ a ≤ s.1 ∧ s.1 ≤ H) ∨
  (s.2 = .west ∧ 0 ≤ s.1 ∧ s.1 ≤ H-a)

theorem reduced_bounds {a H : Int} {s : Int × Direction}
    (hs : horizontalLegal a H s) :
    0 ≤ reduced a s ∧ reduced a s ≤ H-a := by
  rcases hs with ⟨hd, hlo, hhi⟩ | ⟨hd, hlo, hhi⟩ <;>
    simp [reduced, hd] <;> omega

/-- Every two-step horizontal transition is an edge in a modular rotation graph.
The final two alternatives are precisely the same-heading exceptional edges. -/
theorem reduced_two_step {a b : Int} {s : Int × Direction} {c e : Bool}
    (hs : horizontal s.2) :
    let t := succPQ a b (succPQ a b s c) e
    (reduced a t = reduced a s + b ∧ t.2 ≠ s.2) ∨
    (reduced a t = reduced a s - b ∧ t.2 ≠ s.2) ∨
    (s.2 = .east ∧ t.2 = .east ∧
      (reduced a t = reduced a s + a+b ∨ reduced a t = reduced a s + a-b)) ∨
    (s.2 = .west ∧ t.2 = .west ∧
      (reduced a t = reduced a s - a+b ∨ reduced a t = reduced a s - a-b)) := by
  rcases s with ⟨L, d⟩
  cases d <;> cases c <;> cases e <;>
    simp_all [horizontal, reduced, succPQ, lamPQ, turn,
      Direction.left, Direction.right] <;> omega

/-- In a window of depth 2*a-2, exceptional edges only start at residues
0,...,b-2. This is the missing edge in the contracted rotation cycle. -/
theorem exceptional_band {a b t u : Int} (hb : 0 < b) (h2 : 2*b < a)
    (ht : 0 ≤ t ∧ t ≤ a-2) (hu : 0 ≤ u ∧ u ≤ a-2)
    (he : u = t+a+b ∨ u = t+a-b) :
    u = t+a-b ∧ 0 ≤ t ∧ t ≤ b-2 := by omega

/-- Exact scalar-potential interface for the reduced graph. It is deliberately
conditional: existence of f is not asserted by this theorem. -/
theorem reduced_potential_step {a b t u : Int} {f : Int → Int}
    (hshort : ∀ z, f (z+b) = f z)
    (hlong : ∀ z, 0 ≤ z → z ≤ b-2 → f (z+a-b) = f z+1)
    (hb : 0 < b) (h2 : 2*b < a)
    (ht : 0 ≤ t ∧ t ≤ a-2) (hu : 0 ≤ u ∧ u ≤ a-2) :
    (u = t+b → f u = f t) ∧
    (u = t-b → f u = f t) ∧
    (u = t+a-b → f u = f t+1) ∧
    (u = t-a+b → f u = f t-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; rw [he]; exact hshort t
  · intro he
    have hh := hshort u
    have hh' : u+b = t := by omega
    rw [hh'] at hh
    omega
  · intro he
    rw [he]
    exact hlong t ht.1 (by omega)
  · intro he
    have hh := hlong u hu.1 (by omega)
    have hh' : u+a-b = t := by omega
    rw [hh'] at hh
    omega

def S (a b : Int) (s : Int × Direction) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ 2*a-2 ∧
  match s.2 with
  | .east => a ≤ s.1
  | .west => s.1 ≤ a-2
  | .north => s.1 ≤ a-2+b ∨ a+b ≤ s.1
  | .south => s.1 ≤ a-2-b ∨ a-b ≤ s.1

def X (a b : Int) (f : Int → Int) (L : Int) : Direction → Int
  | .east => f (L-a)
  | .west => f L-1
  | .north => if a+b ≤ L then f (L-b-a) else f (L-b)-1
  | .south => if a-b ≤ L then f (L+b-a) else f (L+b)-1

theorem closure {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (h2 : 2*b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 2*a-2) :
    S a b (succPQ a b s c) := by
  rcases s with ⟨L, d⟩
  cases d <;> cases c <;>
    simp_all [S, succPQ, lamPQ, turn, Direction.left, Direction.right] <;> omega

theorem recurrence {a b : Int} {f : Int → Int} {s : Int × Direction} {c : Bool}
    (hshort : ∀ t, f (t+b) = f t)
    (hlong : ∀ t, 0 ≤ t → t ≤ b-2 → f (t+a-b) = f t+1)
    (hb : 0 < b) (h2 : 2*b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 2*a-2) :
    X a b f (succPQ a b s c).1 (succPQ a b s c).2 =
      X a b f s.1 s.2 + (u34 (turn c s.2)).1 := by
  have hminus (t : Int) : f (t-b) = f t := by
    have := hshort (t-b)
    have he : t-b+b=t := by omega
    rw [he] at this
    omega
  rcases s with ⟨L, d⟩
  cases d <;> cases c <;>
    simp_all [S, succPQ, lamPQ, turn, Direction.left, Direction.right, X, u34] <;>
    (try split) <;> (try simp_all [← Int.sub_eq_add_neg]) <;> try omega
  · have he : L-b-a = (L-a)-b := by omega
    rw [he, hminus]
  · have hh := hlong (L-a) (by omega) (by omega)
    have he : L-a+a = L := by omega
    rw [he] at hh
    omega
  · have he : L+b-a = (L-a)+b := by omega
    rw [he, hshort]
  · have hh := hlong (L+b-a) (by omega) (by omega)
    have he : L+b-a+a = L+b := by omega
    rw [he, hshort] at hh
    omega

theorem no_drift_of_depth {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} (hb : 0 < b) (h2 : 2*b < a)
    (hg : Int.gcd a b = 1)
    (hper : wordTrace w (n0+P) =
      (addPoint (b,-a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a b (wordPos w n0) = M)
    (hmax : ∀ m, lvl a b (wordPos w m) ≤ M)
    (hmin : ∀ m, M-(2*a-2) ≤ lvl a b (wordPos w m)) : False := by
  obtain ⟨f, hf, hfl⟩ := coprime_potential_exists (by omega : 0 ≤ a) hb hg
  have hleg (n : Nat) :
      0 ≤ (sigmaPQ a b (2*a-2) w M n0 n).1 ∧
      (sigmaPQ a b (2*a-2) w M n0 n).1 ≤ 2*a-2 := by
    have := hmin (n0+n)
    have := hmax (n0+n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, S a b (sigmaPQ a b (2*a-2) w M n0 n) := by
    intro n
    induction n with
    | zero =>
      simp only [sigmaPQ, Nat.add_zero, hlev0, hdir0, S]
      omega
    | succ n ih =>
      rw [sigmaPQ_succ]
      apply closure hb h2 ih
      rw [← sigmaPQ_succ]
      exact hleg (n+1)
  have hstep (n : Nat) :
      X a b f (sigmaPQ a b (2*a-2) w M n0 (n+1)).1
        (sigmaPQ a b (2*a-2) w M n0 (n+1)).2 =
      X a b f (sigmaPQ a b (2*a-2) w M n0 n).1
        (sigmaPQ a b (2*a-2) w M n0 n).2 +
      ((wordPos w (n0+n+1)).1 - (wordPos w (n0+n)).1) := by
    have hr := recurrence (c := w (n0+n)) hf hfl hb h2 (hmem n)
      (by rw [← sigmaPQ_succ]; exact hleg (n+1))
    rw [sigmaPQ_succ, hr]
    have hp : wordPos w (n0+n+1) =
        move (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2) := rfl
    have hd := congrArg Prod.fst
      (subPoint_move_u (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2))
    simp only [subPoint] at hd
    simpa only [sigmaPQ, hp] using congrArg
      (fun z => X a b f (sigmaPQ a b (2*a-2) w M n0 n).1
        (sigmaPQ a b (2*a-2) w M n0 n).2 + z) hd.symm
  have ht : ∀ n, X a b f (sigmaPQ a b (2*a-2) w M n0 n).1
      (sigmaPQ a b (2*a-2) w M n0 n).2 =
      X a b f (2*a-2) .east + (wordPos w (n0+n)).1 - (wordPos w n0).1 := by
    intro n
    induction n with
    | zero =>
      simp only [sigmaPQ, Nat.add_zero, hdir0, hlev0]
      have he : M-(M-(2*a-2)) = 2*a-2 := by omega
      rw [he]
      omega
    | succ n ih => rw [hstep, ih]; simp only [Nat.add_assoc]; omega
  have hp := congrArg Prod.fst hper
  change wordPos w (n0+P) = addPoint (b,-a) (wordPos w n0) at hp
  have hd := congrArg Prod.snd hper
  have hl : lvl a b (wordPos w (n0+P)) = M := by
    rw [hp, lvl_addPoint, hlev0]
    simp only [lvl, Int.mul_neg, Int.mul_comm b a]
    omega
  have htP := ht P
  simp only [sigmaPQ, hd, hdir0, hl] at htP
  have he : M-(M-(2*a-2)) = 2*a-2 := by omega
  rw [he] at htP
  have hx := congrArg Prod.fst hp
  simp only [addPoint] at hx
  omega

/-- Universal coprime bound, with the original consistent-word hypotheses. -/
theorem coprime_depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2*b < a) (hg : Int.gcd a b = 1)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b,-a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    2*a-1 ≤ H := by
  by_cases hlt : H < 2*a-1
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists hb (by omega) h hdrift hMex hmaxP
    have hmin : ∀ m, M-(2*a-2) ≤ lvl a b (wordPos (repeatWord P w) m) := by
      intro m
      have := hH m
      omega
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth hb h2 hg hper hdir0 hlev0 hmax hmin
  · omega

/-- Complete requested bound for b=1, inherited from the universal R39 theorem. -/
theorem depth_bound_b_one {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : 2 < a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 1 (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a 1 (wordPos (repeatWord P w) m)) :
    2*a-1 ≤ H := by
  exact Structural39Universal2a.depth_bound (by decide) (by omega)
    h hdrift hMex hmaxP hH

#print axioms drift_divisibility
#print axioms bezout_nat
#print axioms bezout_positive
#print axioms rank_short
#print axioms rank_long
#print axioms rank_positive
#print axioms explicit_potential
#print axioms coprime_potential_exists
#print axioms zero_drift_of_small_horizontal
#print axioms reduced_bounds
#print axioms reduced_two_step
#print axioms exceptional_band
#print axioms reduced_potential_step
#print axioms depth_bound_b_one
#print axioms closure
#print axioms recurrence
#print axioms no_drift_of_depth
#print axioms coprime_depth_bound

end LangtonsAnt.Structural40Coprime2a
