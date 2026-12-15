import SuffixSavings

/-!
# Read-language denominators for black cache events

The interval of n transitions is [a,a+n); its covering dictionary
uses the n+1 snapshots [a,a+n]. A miss in this module is a
black miss in the sense of BlackCountBound. In particular the
event bound is on the sum of black misses and black evictions.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

variable {s : State} {W a n : Nat} {D : List (List Bool)}

theorem sizes (s : State) (W a n : Nat) :
    0<(seen s W a n).length ∧ (seen s W a n).length≤count W ∧
      count W≤2^W ∧ 10^W*count W ≤ 14*17^W :=
  ⟨List.length_pos_of_mem (observed s W a n 0 (Nat.zero_le _)),observed_size _ _ _ _,
    binary _,Pigment.Calyx.exponential _⟩

theorem local_events (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    n+1≤(mark s W a n+1)*(seen s W a n).length :=
  tally hW ha (observed _ _ _ _)

theorem repeated (ha : W≤a)
    (h : readSuffix s W a = readSuffix s W (a+n)) :
    liveDelta s W a n=0 := by
  have hh := cacheLive_length_eq_of_suffix ha (by omega) h
  rw [liveDelta,hh,Int.sub_self]

theorem two_sided (hW : 0<W) (ha : W≤a) (h : Covers s W a n D)
    (he : drift s a n=liveDelta s W a n) :
    ((n/D.length : Nat) : Int) ≤ 2*missCount s W a n ∧
      ((n/D.length : Nat) : Int) ≤ 2*evictionCount s W a n := by
  have ht := signed hW ha h
  omega

theorem balanced_repeat (hW : 0<W) (ha : W≤a)
    (hr : readSuffix s W a=readSuffix s W (a+n)) (hg : drift s a n=0) :
    ((n/count W : Nat) : Int) ≤ 2*missCount s W a n ∧
      ((n/count W : Nat) : Int) ≤ 2*evictionCount s W a n :=
  two_sided hW ha (all_words s W a n) (hg.trans (repeated ha hr).symm)

theorem window (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/count W : Nat) : Int) ≤ drift s a n+W+2*missCount s W a n ∧
      ((n/count W : Nat) : Int)+drift s a n ≤ W+2*evictionCount s W a n := by
  have ht := signed_global s hW ha n
  have h₀ := cacheLive_length_le s W a
  have h₁ := cacheLive_length_le s W (a+n)
  unfold liveDelta at ht
  omega

theorem no_misses (hW : 0<W) (ha : W≤a) (hm : missCount s W a n=0) :
    ((n/count W : Nat) : Int)+liveDelta s W a n ≤ drift s a n := by
  have := (signed_global s hW ha n).1
  omega

end LangtonsAnt.BlackCountBound.Lexicon
