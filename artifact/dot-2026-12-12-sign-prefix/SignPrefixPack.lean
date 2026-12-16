import SignPrefixDigit

/-!
# Exact packing of a scalar reset prefix

The first n moves have n+1 Hamming snapshots, starting at zero.
Each difference is ±1. A packed-bit equality for these signals is
equivalent to equality of *all* the snapshot counts.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open BlackCountBound.Sluice.HueMarks (cost)

def pack (d : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pack d n + if d n then 2^n else 0

def down (H : Nat → Nat) (i : Nat) := decide (H (i+1)<H i)
def key (H : Nat → Nat) (n : Nat) := pack (down H) n
def word (i n : Nat) := pack (digit i) n

variable {d e : Nat → Bool} {n : Nat} {s z : State}

theorem range (d : Nat → Bool) (n : Nat) : pack d n<2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,Nat.pow_succ];split <;> omega

theorem append :
    pack d (n+1)=pack e (n+1) ↔ pack d n=pack e n ∧ d n=e n := by
  have ha := range d n
  have hb := range e n
  rw [pack,pack]
  cases d n <;> cases e n <;> simp <;> omega

theorem exact_bits :
    pack d n=pack e n ↔ ∀ k, k<n → d k=e k := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [append,ih]
    constructor
    · rintro ⟨h,he⟩ k hk
      by_cases ht : k=n
      · rwa [ht]
      exact h _ (by omega)
    exact fun h => ⟨fun _ hk => h _ (by omega),h _ (by omega)⟩

theorem observe (s : State) : down (cost s)=signal s.board s := by
  funext i
  have hh := difference s i
  rw [down]
  unfold increment turnSign at hh
  cases he : signal s.board s i <;> simp [he] at hh ⊢ <;> omega

theorem exact_counts : key (cost s) n=key (cost z) n ↔
    ∀ k, k≤n → cost s k=cost z k := by
  rw [key,key,exact_bits]
  constructor
  · rw [observe,observe]
    intro h k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := difference s k
      rw [h k (by omega),←difference z] at hs
      unfold increment at hs
      have := ih (by omega)
      omega
  intro h k hk
  rw [down,down,h k (by omega),h (k+1) (by omega)]

theorem truncated {m : Nat} (hm : m≤n) (h : key (cost s) n=key (cost z) n) :
    key (cost s) m=key (cost z) m :=
  exact_counts.mpr fun _ hk => exact_counts.mp h _ (Nat.le_trans hk hm)

end LangtonsAnt.SignTrace.Pulse.Prefix
