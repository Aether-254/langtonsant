import CaseIDiagonalBarrier

/-!
# The exact width of the relaxed oblique word problem

Allow arbitrary read bits: the pose after each step is computed by
wordTrace, but the bits need not satisfy ConsistentWord. Write t = a-b,
g = gcd(2*b,t), 0 ≤ b < a. A north-closing word of drift (b,-a)
exists in some width-H level window iff t is even and 2*a+b-g ≤ H.

Construction: E, then a pairs of S followed by a horizontal step, then
S W N. Measured from the top level a, horizontal depths evolve by the
rotation d ↦ d-t mod 2a. All are multiples of g; all vertical depths
after S are b deeper. When t is even the a-th rotation returns to depth
zero. This is a word-geometric witness only, not a consistent ant orbit.
-/

namespace LangtonsAnt.CaseIDiagonalSharp

open CaseIDiagonalBarrier

def x (a b : Int) : Nat → Int
  | 0 => 1
  | i+1 =>
    let X := x a b i
    if a-b ≤ a - a*X + b*(i : Int) then X+1 else X-1

def d (a b : Int) (i : Nat) : Int := a - a*x a b i + b*(i : Int)

def g (a b : Int) : Int := Int.gcd (2*b) (a-b)

theorem d_next (a b : Int) (i : Nat) :
    d a b (i+1) = if a-b ≤ d a b i then d a b i - (a-b)
      else d a b i - (a-b) + 2*a := by
  unfold d
  rw [x]
  split <;> simp only [Int.natCast_succ, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem g_dvd_two_a (a b : Int) : g a b ∣ 2*a := by
  have ht : g a b ∣ a-b := Int.gcd_dvd_right _ _
  have hb : g a b ∣ 2*b := Int.gcd_dvd_left _ _
  rw [show 2*a = 2*(a-b)+2*b by omega]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_right ht) hb

theorem d_invariant {a b : Int} (hb : 0 ≤ b) (ht : b < a) (i : Nat) :
    0 ≤ d a b i ∧ d a b i < 2*a ∧ g a b ∣ d a b i ∧
    2*a ∣ d a b i + (a-b)*(i : Int) := by
  induction i with
  | zero => simp [d,x]; omega
  | succ i ih =>
    obtain ⟨h0,h2,hg,hi⟩ := ih
    have ht' : g a b ∣ a-b := Int.gcd_dvd_right _ _
    rw [d_next, Int.natCast_succ, Int.mul_add, Int.mul_one]
    split
    · refine ⟨by omega, by omega, Int.dvd_sub hg ht', ?_⟩
      rwa [show d a b i - (a-b) + ((a-b)*(i : Int)+(a-b)) =
        d a b i + (a-b)*(i : Int) by omega]
    · refine ⟨by omega, by omega, Int.dvd_add (Int.dvd_sub hg ht') (g_dvd_two_a a b), ?_⟩
      rw [show d a b i - (a-b) + 2*a + ((a-b)*(i : Int)+(a-b)) =
        d a b i + (a-b)*(i : Int) + 2*a by omega]
      exact Int.dvd_add hi (Int.dvd_refl _)

theorem d_bounds {a b : Int} (hb : 0 ≤ b) (ht : b < a) (i : Nat) :
    0 ≤ d a b i ∧ d a b i ≤ 2*a - g a b := by
  obtain ⟨h0,h2,hg,_⟩ := d_invariant hb ht i
  have hh := Int.le_of_dvd (show 0 < 2*a-d a b i by omega)
    (Int.dvd_sub (g_dvd_two_a a b) hg)
  omega

theorem x_last {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0) :
    x a b a.toNat = b+1 := by
  obtain ⟨h0,h2,_,hi⟩ := d_invariant hb ht a.toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ a by omega)] at hi
  have hd : 2*a ∣ (a-b)*a := by
    obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr he
    refine ⟨k, ?_⟩
    rw [hk, Int.mul_assoc, Int.mul_comm k a, Int.mul_assoc]
  have hZ : 2*a ∣ d a b a.toNat := by
    simpa only [Int.add_sub_cancel] using Int.dvd_sub hi hd
  have heq : d a b a.toNat = 0 := by
    by_cases hn : 0 < d a b a.toNat
    · have := Int.le_of_dvd hn hZ; omega
    · omega
  rw [d, Int.toNat_of_nonneg (show 0 ≤ a by omega), Int.mul_comm b a] at heq
  apply (Int.mul_eq_mul_left_iff (show a ≠ 0 by omega)).mp
  rw [Int.mul_add, Int.mul_one]
  omega

def east (a b : Int) (N : Nat) : Nat → Bool
  | 0 => true
  | i+1 => decide (i < N ∧ a-b ≤ d a b i)

/-- The read bit sequence: first E from N, a south/horizontal pairs, S W N. -/
def zig (a b : Int) (N n : Nat) : Bool :=
  if n % 2 = 0 then
    if n = 0 then false else east a b N (n/2)
  else if n = 2*N+3 then false else !(east a b N (n/2))

def heading (e : Bool) : Direction := if e then .east else .west

theorem down_read (e : Bool) : turn (!e) (heading e) = .south := by cases e <;> rfl

theorem across_read (e : Bool) : turn e .south = heading e := by cases e <;> rfl

theorem down_bit {a b : Int} {N i : Nat} (hi : i ≤ N) :
    zig a b N (2*i+1) = !(east a b N i) := by
  unfold zig
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem across_bit (a b : Int) (N i : Nat) :
    zig a b N (2*i+2) = east a b N (i+1) := by
  unfold zig
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show (2*i+2)/2 = i+1 by omega]

theorem south_pose {a b : Int} {N i : Nat} (hi : i ≤ N)
    (hh : wordTrace (zig a b N) (2*i+1) =
      ((x a b i, -(i:Int)), heading (east a b N i))) :
    wordTrace (zig a b N) (2*i+2) = ((x a b i, -(i:Int)-1), .south) := by
  rw [wordTrace, hh, down_bit hi]
  dsimp only
  rw [down_read]
  rfl

theorem across_pose {a b : Int} {N i : Nat} (hi : i ≤ N) :
    wordTrace (zig a b N) (2*i+1) =
      ((x a b i, -(i:Int)), heading (east a b N i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hs := south_pose (show i ≤ N by omega) (ih (by omega))
    rw [show 2*(i+1)+1 = 2*i+2+1 by omega, wordTrace, hs, across_bit]
    dsimp only
    rw [across_read]
    have hlt : i < N := by omega
    by_cases hq : a-b ≤ d a b i
    · unfold d at hq
      simp [x, east, heading, d, hlt, hq, move]
      omega
    · unfold d at hq
      simp [x, east, heading, d, hlt, hq, move]
      omega

theorem last_west (a b : Int) (N : Nat) :
    wordTrace (zig a b N) (2*N+3) = ((x a b N - 1, -(N:Int)-1), .west) := by
  have hs := south_pose (a := a) (b := b) (Nat.le_refl N) (across_pose (Nat.le_refl N))
  rw [wordTrace, hs, across_bit]
  simp [east, turn, Direction.right, move]

theorem last_north (a b : Int) (N : Nat) :
    wordTrace (zig a b N) (2*N+4) = ((x a b N - 1, -(N:Int)), .north) := by
  have hlast : zig a b N (2*N+3) = false := by unfold zig; rw [ite_eq_right (by omega), ite_eq_left rfl]
  rw [wordTrace, last_west, hlast]
  simp [turn, Direction.right, move]

theorem zig_depth {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0)
    (n : Nat) (hn : n < 2*a.toNat+4) :
    0 ≤ depth a b a (wordPos (zig a b a.toNat) n) ∧
      depth a b a (wordPos (zig a b a.toNat) n) ≤ 2*a+b-g a b := by
  have hpos : 0 < a := by omega
  have hgt := Int.le_of_dvd (show 0 < a-b by omega)
    (Int.gcd_dvd_right (2*b) (a-b))
  change g a b ≤ a-b at hgt
  by_cases h0 : n = 0
  · subst n
    simp [wordPos, wordTrace, depth]
    omega
  by_cases hlast : n = 2*a.toNat+3
  · subst n
    unfold wordPos
    rw [last_west, x_last hb ht he]
    simp only [depth, Int.toNat_of_nonneg (show 0 ≤ a by omega), Int.mul_sub, Int.mul_neg,
      Int.add_sub_cancel, Int.mul_one, Int.mul_comm b a]
    omega
  by_cases hodd : n%2 = 1
  · let i := n/2
    have hi : i ≤ a.toNat := by unfold i; omega
    have hne : n = 2*i+1 := by unfold i; omega
    have hd := d_bounds hb ht i
    rw [hne, wordPos, across_pose hi]
    unfold d at hd
    simp only [depth, Int.mul_neg]
    omega
  · let i := n/2 - 1
    have hi : i ≤ a.toNat := by unfold i; omega
    have hne : n = 2*i+2 := by unfold i; omega
    have hd := d_bounds hb ht i
    rw [hne, wordPos, south_pose hi (across_pose hi)]
    unfold d at hd
    simp only [depth, Int.mul_neg, Int.mul_sub, Int.mul_one]
    omega

theorem zig_pose {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0) :
    wordTrace (zig a b a.toNat) (2*a.toNat+4) = ((b,-a),.north) := by
  rw [last_north, x_last hb ht he, Int.toNat_of_nonneg (show 0 ≤ a by omega)]
  simp

/-- A purely geometric period: no read-consistency constraint. -/
def WindowWord (a b H : Int) : Prop :=
  ∃ (P : Nat) (w : Nat → Bool) (M : Int), (wordTrace w P).2 = .north ∧
    wordDrift P w = (b,-a) ∧
    ∀ n, n < P → 0 ≤ depth a b M (wordPos w n) ∧ depth a b M (wordPos w n) ≤ H

theorem zig_attains {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0) :
    WindowWord a b (2*a+b-g a b) := by
  have hh := zig_pose hb ht he
  exact ⟨2*a.toNat+4, zig a b a.toNat, a, congrArg Prod.snd hh, congrArg Prod.fst hh,
    zig_depth hb ht he⟩

theorem descent_parity (w : Nat → Bool) (n : Nat) :
    descent (wordPos w n) % 2 = (n : Int) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : wordPos w (n+1) = move (wordPos w n) (turn (w n) (wordTrace w n).2) := rfl
    rw [hp]
    cases turn (w n) (wordTrace w n).2 <;> simp only [descent, move] at ih ⊢ <;> omega

theorem drift_parity {a b : Int} {P : Nat} {w : Nat → Bool}
    (hdir : (wordTrace w P).2 = .north) (hdrift : wordDrift P w = (b,-a)) :
    (a-b)%2 = 0 := by
  have hax := wordTrace_axis w P
  rw [hdir] at hax
  have hp := descent_parity w P
  change wordPos w P = (b,-a) at hdrift
  rw [hdrift] at hp
  simp [Direction.horizontal] at hax
  simp only [descent] at hp
  omega

/-- Exact classification of the relaxed alternating-axis window problem. -/
theorem window_word_iff {a b H : Int} (hb : 0 ≤ b) (ht : b < a) :
    WindowWord a b H ↔ (a-b)%2 = 0 ∧ 2*a+b-(Int.gcd (2*b) (a-b) : Int) ≤ H := by
  constructor
  · rintro ⟨P, w, M, hdir, hdrift, hwin⟩
    refine ⟨drift_parity hdir hdrift, period_depth_bound (M := M) hb ht hdir hdrift ?_ ?_⟩
    · intro n hn
      have h := (hwin n hn).1
      unfold depth at h
      omega
    · intro n hn
      have h := (hwin n hn).2
      unfold depth at h
      omega
  · rintro ⟨he,hH⟩
    obtain ⟨P,w,M,hdir,hdrift,hwin⟩ := zig_attains hb ht he
    refine ⟨P,w,M,hdir,hdrift,fun n hn => ?_⟩
    have h := hwin n hn
    unfold g at h
    omega

/-- Family 18 at t=4: 111, not the earlier target 110, is the
least geometrically feasible window width. -/
theorem family18_t4 : WindowWord 39 35 111 ∧ ¬ WindowWord 39 35 110 := by
  rw [window_word_iff (by decide) (by decide), window_word_iff (by decide) (by decide)]
  decide

/-! The geometry witness necessarily fails the read test at phase 2.
This is a proof of non-consistency for this construction only. -/

theorem y_above_last {a b : Int} {N j : Nat} (hj : j < 2*N+2) :
    -(N:Int) ≤ (wordPos (zig a b N) j).2 := by
  by_cases h0 : j = 0
  · subst j; simp [wordPos, wordTrace]
  by_cases he : j%2 = 1
  · let i := j/2
    have hi : i ≤ N := by unfold i; omega
    rw [show j = 2*i+1 by unfold i; omega, wordPos, across_pose hi]
    dsimp only
    omega
  · let i := j/2-1
    have hi : i < N := by unfold i; omega
    rw [show j = 2*i+2 by unfold i; omega, wordPos,
      south_pose (Nat.le_of_lt hi) (across_pose (Nat.le_of_lt hi))]
    dsimp only
    omega

theorem prior_two {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0) :
    ∀ j, j ∈ priorPhases (2*a.toNat+4) (zig a b a.toNat) 2 ↔ j = 2*a.toNat+2 := by
  have ha : 0 < a := by omega
  have ha' : (a.toNat : Int) = a := Int.toNat_of_nonneg (by omega)
  have hdrift : wordDrift (2*a.toNat+4) (zig a b a.toNat) = (b,-a) :=
    congrArg Prod.fst (zig_pose hb ht he)
  have hv : wordDrift (2*a.toNat+4) (zig a b a.toNat) ≠ (0,0) := by
    rw [hdrift]
    intro h
    have hh := congrArg Prod.snd h
    change -a = 0 at hh
    omega
  have h2 : wordPos (zig a b a.toNat) 2 = (1,-1) := by
    change wordPos (zig a b a.toNat) (2*0+2) = _
    rw [wordPos, south_pose (Nat.zero_le _) (across_pose (Nat.zero_le _))]
    rfl
  intro j
  rw [mem_priorPhases hv, hdrift]
  constructor
  · rintro ⟨hj,hj0⟩
    rcases hj0 with ⟨hlt,hx⟩|⟨k,hk,hx⟩
    · rw [h2] at hx
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with h|h <;> subst j
      · change ((0,0) : Point) = (1,-1) at hx
        contradiction
      · change ((1,0) : Point) = (1,-1) at hx
        contradiction
    · rw [h2] at hx
      have hy := congrArg Prod.snd hx
      simp only [addPoint, scalePoint, Int.mul_neg] at hy
      have hka : a ≤ (k:Int)*a := by
        have hm := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (k:Int) by omega)
          (show 0 ≤ a by omega)
        rwa [Int.one_mul] at hm
      by_cases hlo : j < 2*a.toNat+2
      · have := y_above_last (a := a) (b := b) hlo
        omega
      by_cases hl : j = 2*a.toNat+3
      · rw [hl, wordPos, last_west, x_last hb ht he] at hx
        have hxx := congrArg Prod.fst hx
        simp only [addPoint, scalePoint] at hxx
        have hmb := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (k:Int) by omega) hb
        rw [Int.one_mul] at hmb
        omega
      omega
  · intro hj
    subst j
    refine ⟨by omega, Or.inr ⟨1,by decide,?_⟩⟩
    rw [h2, wordPos, south_pose (Nat.le_refl _) (across_pose (Nat.le_refl _)),
      x_last hb ht he, ha']
    simp [addPoint, scalePoint]
    omega

theorem nodup_single {l : List Nat} {i : Nat} (hl : l.Nodup)
    (hm : ∀ j, j ∈ l ↔ j = i) : l = [i] := by
  cases l with
  | nil => have hx := (hm i).mpr rfl; contradiction
  | cons x xs =>
    have he : x = i := (hm x).mp (by simp)
    subst x
    have hnil : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      have he : j = i := (hm j).mp (by simp [hj])
      subst j
      exact (List.nodup_cons.mp hl).1 hj
    rw [hnil]

theorem zig_not_consistent {a b : Int} (hb : 0 ≤ b) (ht : b < a) (he : (a-b)%2 = 0) :
    ¬ ConsistentWord (2*a.toNat+4) (zig a b a.toNat) := by
  intro h
  have hp := nodup_single (priorPhases_nodup _ _ _) (prior_two hb ht he)
  have hc := h.2.2 2 (by omega)
  have hr : zig a b a.toNat (2*0+2) = false := by
    rw [across_bit]
    simp [east, d, x]
    omega
  change zig a b a.toNat 2 = false at hr
  rw [hr,hp] at hc
  contradiction

end LangtonsAnt.CaseIDiagonalSharp
