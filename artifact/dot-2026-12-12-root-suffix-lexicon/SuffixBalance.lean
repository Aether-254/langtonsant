import SuffixLanguage

/-!
# Signed growth and finite-board accounting

The actual change of live cache size is retained instead of
immediately replacing it by its worst loss −W. On arbitrary boards
the role of net black growth is played by signed turn balance. On
finite boards the exact endpoint black populations may be used.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

def drift (s : State) (a n : Nat) :=
  wordGrowthInt n (readColor (run s a))

def liveDelta (s : State) (W a n : Nat) : Int :=
  (cacheLive s W (a+n)).length - (cacheLive s W a).length

variable {s : State} {W a n N k : Nat} {D : List (List Bool)}

theorem flux (s : State) (hW : 0<W) (a n : Nat) :
    drift s a n-liveDelta s W a n =
      evictionCount s W a n-missCount s W a n := by
  have h := cache_balance_interval s hW a n
  have hx : sumFrom (fun i => turnMass (readColor s i)) a n = drift s a n := by
    simp only [drift,sumFrom_eq_range,turnMass_eq_turnSign,wordGrowthInt_eq_sum_turnSign,
      readColor,run_add]
  rw [hx] at h
  unfold liveDelta evictionCount missCount
  omega

theorem signed (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    ((n/D.length : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/D.length : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n := by
  have hv := dictionary hW ha h
  have hu := flux s hW a n
  omega

theorem signed_global (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/count W : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/count W : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n :=
  signed hW ha (all_words s W a n)

theorem accounted (f : FiniteState) (hf : f.black.Nodup) (hW : 0<W)
    (ha : W≤a) (h : Covers f.toState W a n D) :
    ((f.run a).black.length : Int) + liveDelta f.toState W a n +
      (n/D.length : Nat) - 2*missCount f.toState W a n ≤
      ((f.run (a+n)).black.length : Int) := by
  have hb := black_cache_balance f hf hW a n
  have ht := dictionary hW ha h
  unfold liveDelta
  omega

theorem board (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : W≤a) (h : Covers s W a n D) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s W a n + (n/D.length : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := accounted f hf hW ha h
  rwa [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at ht

theorem finite (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : W≤a) (n : Nat) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s W a n + (n/count W : Nat) -
      2*missCount s W a n ≤ (B.length : Int) :=
  board hs hW ha (all_words s W a n) A B hA hB eA eB

theorem finite_prefix (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (hN : W≤N) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s W).board p=true)
    (eB : ∀ p, p∈B ↔ (run s N).board p=true) :
    (A.length : Int) - W + ((N-W)/count W : Nat) -
      2*missCount s W W (N-W) ≤ (B.length : Int) := by
  have he : ∀ p, p∈B ↔ (run s (W+(N-W))).board p=true := by
    rwa [Nat.add_sub_of_le hN]
  have ht := finite s hs hW (Nat.le_refl W) (N-W) A B hA hB eA he
  have := cacheLive_length_le s W W
  unfold liveDelta at ht
  omega

end LangtonsAnt.BlackCountBound.Lexicon
