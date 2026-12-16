import QuietMarksCode

/-!
# The small-endpoint physical code

Given both scalar endpoint distances, choose the smaller one
without any extra selector bit. An arbitrary pair of endpoints
may be used, with no restriction on the reference board or gap.
The bound is sufficient, not an optimality assertion.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open HuePascal (choose)

def chooseRight (A B : Nat) := decide (B<A)

def decode (A B n k v i : Nat) :=
  answer (chooseRight A B) (min A B) n k v i

def Limited (n k K : Nat) :=
  ∃ d : Nat → Nat → Nat → Nat → Nat,
    ∀ (s : State) (a : Nat), min (cost s a) (cost s (a+n))≤k →
      ∃ v<K, ∀ i, i≤n → d (cost s a) (cost s (a+n)) v i=cost s (a+i)

variable {n k K L : Nat}

theorem chosen (s : State) (a n : Nat) :
    cost s (a+anchor (chooseRight (cost s a) (cost s (a+n))) n)=
      min (cost s a) (cost s (a+n)) := by
  unfold chooseRight anchor
  simp only [decide_eq_true_eq]
  split
  · omega
  rw [Nat.add_zero]
  omega

theorem bracket (s : State) (a n : Nat) (h : min (cost s a) (cost s (a+n))≤k) :
    ∃ v<size n k, ∀ i, i≤n →
      decode (cost s a) (cost s (a+n)) n k v i=cost s (a+i) := by
  obtain ⟨v,hv,hd,_⟩ := shared (Nat.le_trans (Nat.le_of_eq (chosen s a n)) h)
  rw [chosen] at hd
  exact ⟨v,hv,hd⟩

theorem small (s : State) (a n : Nat) :
    let A := cost s a
    let B := cost s (a+n)
    ∃ v<size n (min A B), ∀ i, i≤n → decode A B n (min A B) v i=cost s (a+i) :=
  bracket s a n (Nat.le_refl _)

theorem Limited.mono (h : Limited n k K) (hle : K≤L) : Limited n k L := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  intro s a hs
  obtain ⟨v,hv,he⟩ := hd s a hs
  exact ⟨v,Nat.lt_of_lt_of_le hv hle,he⟩

theorem limited (n k : Nat) : Limited n k (size n k) :=
  ⟨fun A B => decode A B n k,fun s a => bracket s a n⟩

theorem capped (n k : Nat) :
    Limited n k (14*17^n*((List.range (k+1)).map (choose n)).sum / 10^n) := by
  apply (limited n k).mono
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10))).mpr
  rw [Nat.mul_comm]
  exact binomial n k

theorem zero (n : Nat) : Limited n 0 (Lexicon.count n) := by
  apply (limited n 0).mono
  simpa using budget n 0

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
