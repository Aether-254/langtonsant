import SluiceObserved

/-!
# Trimmed black-cache event bounds

For W>0 let L(W) count legal W-read words. The denominator is
D(W)=1+(3L(W)−L(W+1))/2. The interval [a,a+n) is a window of
n transitions; both the misses and the evictions are black-only.
Signed accounting uses the exact change of live cache size.
Finite endpoint counts require a finite-support initial board.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open Lexicon (count drift liveDelta)

variable {s : State} {W a n N : Nat}

theorem formula (hW : 0<W) :
    denominator W=1+(3*count W-count (W+1))/2 := by
  have := size hW
  have hp := positive W
  omega

theorem signed (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/denominator W : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/denominator W : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n := by
  have hb := event_bound s hW ha n
  have hh := Lexicon.flux s hW a n
  omega

theorem balanced_repeat (hW : 0<W) (ha : W≤a)
    (hr : readSuffix s W a=readSuffix s W (a+n)) (hg : drift s a n=0) :
    ((n/denominator W : Nat) : Int) ≤ 2*missCount s W a n ∧
      ((n/denominator W : Nat) : Int) ≤ 2*evictionCount s W a n := by
  have ht := signed s hW ha n
  rw [hg,Lexicon.repeated ha hr] at ht
  omega

theorem accounted (f : FiniteState) (hf : f.black.Nodup) (hW : 0<W)
    (ha : W≤a) (n : Nat) :
    ((f.run a).black.length : Int) + liveDelta f.toState W a n +
      (n/denominator W : Nat) - 2*missCount f.toState W a n ≤
      ((f.run (a+n)).black.length : Int) := by
  have hb := black_cache_balance f hf hW a n
  have ht := event_bound f.toState hW ha n
  unfold liveDelta
  omega

theorem finite (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : W≤a) (n : Nat) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s W a n + (n/denominator W : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := accounted f hf hW ha n
  rwa [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at ht

theorem finite_prefix (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (hN : W≤N) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s W).board p=true)
    (eB : ∀ p, p∈B ↔ (run s N).board p=true) :
    (A.length : Int) - W + ((N-W)/denominator W : Nat) -
      2*missCount s W W (N-W) ≤ (B.length : Int) := by
  have he : ∀ p, p∈B ↔ (run s (W+(N-W))).board p=true := by
    rwa [Nat.add_sub_of_le hN]
  have ht := finite s hs hW (Nat.le_refl W) (N-W) A B hA hB eA he
  have := cacheLive_length_le s W W
  unfold liveDelta at ht
  omega

end LangtonsAnt.BlackCountBound.Sluice
