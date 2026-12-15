import LagStream

/-!
# No endpoint loss in signed growth or finite black counts

Using the aligned live cache alongside the original black miss
stream saves the full n-transition quotient. Only the black
eviction stream is delayed. For widths one through three the
effective cache has width zero and the turn identity is exact.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open Lexicon (count drift liveDelta Covers)

variable {s : State} {W a n N : Nat} {D : List (List Bool)}

theorem live_zero (s : State) (a n : Nat) : liveDelta s 0 a n=0 := by
  unfold liveDelta
  have := cacheLive_length_le s 0 a
  have := cacheLive_length_le s 0 (a+n)
  omega

theorem shifted_flux (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    drift s a n-liveDelta s (round W) a n =
      evictionCount s W (a+W%4) n - missCount s W a n := by
  by_cases hp : 0<round W
  · rw [delay hp ha,round_misses s W]
    exact Lexicon.flux _ hp _ _
  have hu : W<4 := by unfold round at hp;omega
  have hh := small_pair hW hu s a n
  have ht := small_turns hu s a n
  rw [show round W=0 by omega,live_zero,Nat.mod_eq_of_lt hu]
  omega

theorem signed (hW : 0<W) (ha : round W≤a) (h : Covers s (round W) a n D) :
    ((n/D.length : Nat) : Int)+liveDelta s (round W) a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/D.length : Nat) : Int)+drift s a n ≤
        liveDelta s (round W) a n+2*evictionCount s W (a+W%4) n := by
  have ht := pair_bound hW ha h
  have hu := shifted_flux s hW ha n
  unfold paired at ht
  omega

theorem growth (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    ((n/count (round W) : Nat) : Int)+liveDelta s (round W) a n ≤
      drift s a n+2*missCount s W a n :=
  (signed hW ha (Lexicon.all_words _ _ _ _)).1

theorem ink_gain (f : FiniteState) (hf : f.black.Nodup) (a n : Nat) :
    ((f.run (a+n)).black.length : Int)-(f.run a).black.length=drift f.toState a n := by
  rw [black_balance_interval f hf]
  simp only [drift,sumFrom_eq_range,turnMass_eq_turnSign,wordGrowthInt_eq_sum_turnSign,
    readColor,run_add]

theorem local_finite (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : round W≤a) (h : Covers s (round W) a n D) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s (round W) a n + (n/D.length : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := (signed hW ha h).1
  have hu := ink_gain f hf a n
  rw [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at hu
  omega

theorem finite (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : round W≤a) (n : Nat) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s (round W) a n + (n/count (round W) : Nat) -
      2*missCount s W a n ≤ (B.length : Int) :=
  local_finite hs hW ha (Lexicon.all_words s (round W) a n) A B hA hB eA eB

theorem finite_prefix (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (hN : W≤N) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s W).board p=true)
    (eB : ∀ p, p∈B ↔ (run s N).board p=true) :
    (A.length : Int) - round W + ((N-W)/count (round W) : Nat) -
      2*missCount s W W (N-W) ≤ (B.length : Int) := by
  have he : ∀ p, p∈B ↔ (run s (W+(N-W))).board p=true := by
    rwa [Nat.add_sub_of_le hN]
  have ht := finite s hs hW (Nat.sub_le W (W%4)) (N-W) A B hA hB eA he
  have := cacheLive_length_le s (round W) W
  unfold liveDelta at ht
  omega

end LangtonsAnt.BlackCountBound.Lag
