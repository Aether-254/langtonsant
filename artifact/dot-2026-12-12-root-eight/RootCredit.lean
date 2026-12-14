import RootTape

/-!
# Testing strict running credit and a hit allowance

A positive credit v pays b per further step, and obtains a per visit.
A return impossible within that credit ends the branch. At each new
query, check both a maximum credit and a remaining visit allowance.
-/

namespace LangtonsAnt.RangePower.Root

def stop (b v : Nat) (t : Tape) : Bool :=
  decide (0 < t.delay) && decide (v ≤ b*t.delay)

def certify (a b K : Nat) : Nat → Nat → Nat → Tape → Bool
  | 0,v,_,t => stop b v t
  | m+1,v,r,t =>
    stop b v t ||
      let δ := t.hit
      let u := v+a*δ-b
      (decide (δ ≤ r) && decide (u ≤ K) && t.check
        (fun q => certify a b K m u (r-δ) (t.advance q)))

def rootTest (a b K m r : Nat) := certify a b K m 0 r Tape.fresh

def Alive (a b v : Nat) (s : State) (n : Nat) :=
  ∀ k, 0 < k → k ≤ n → b*k < v + a*visits s k O

variable {a b K m r v n : Nat} {s : State} {t : Tape}

theorem Alive.first (h : Alive a b v s (n+1)) :
    b < v+a*tick s.pos := by
  have hu := h 1 (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.zero_le _))
  rw [split_one] at hu
  simpa [visits,DiagonalStrip.visitTimes] using hu

theorem Alive.tail (h : Alive a b v s (n+1)) :
    Alive a b (v+a*tick s.pos-b) (step s) n := by
  intro k hk he
  have hu := h (k+1) (by omega) (by omega)
  rw [split_one,Nat.mul_add,Nat.mul_add,Nat.mul_one] at hu
  omega

theorem Alive.no_hits (h : Alive a b v s n) (hg : t.Good s)
    (he : stop b v t=true) : visits s n O=0 := by
  simp only [stop,hg.delay,Bool.and_eq_true,decide_eq_true_eq] at he
  apply distance_free
  apply Nat.le_of_not_gt
  intro hn
  have hu := h _ he.1 (Nat.le_of_lt hn)
  rw [distance_free (Nat.le_refl _),Nat.mul_zero] at hu
  omega

theorem certify_bound (hc : certify a b K m v r t=true) (hg : t.Good s)
    (hv : v ≤ K) (hl : Alive a b v s n) :
    visits s n O ≤ r ∧ v+a*visits s n O ≤ b*n+K := by
  induction m generalizing n s t v r with
  | zero =>
    rw [certify] at hc
    rw [hl.no_hits hg hc,Nat.mul_zero]
    omega
  | succ m ih =>
    rw [certify,Bool.or_eq_true] at hc
    rcases hc with hs|hc
    · rw [hl.no_hits hg hs,Nat.mul_zero]
      omega
    simp only [Bool.and_eq_true,decide_eq_true_eq,hg.hit] at hc
    cases n with
    | zero =>
      have he : visits s 0 O=0 := by simp [visits,DiagonalStrip.visitTimes]
      rw [he,Nat.mul_zero]
      omega
    | succ n =>
      have hh := ih (hg.check hc.2) hg.advance hc.1.2 hl.tail
      rw [split_one,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega

theorem fresh_good (h : Canonical s) : Tape.fresh.Good s := by
  simp [Tape.Good,Tape.fresh,h.1,h.2,O, Tape.code]

theorem seal_bound (h : rootTest a b K m r=true) (hs : Canonical s)
    (hl : Alive a b 0 s n) : visits s n O ≤ r ∧ a*visits s n O ≤ b*n+K := by
  simpa using certify_bound h (fresh_good hs) (Nat.zero_le _) hl

end LangtonsAnt.RangePower.Root
