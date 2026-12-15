import QuietOptimal

/-!
# Exact black-cache quiet length and finite cutoff tests

For a proposed cutoff d evaluate only d transitions per legal
word: the test does not need to evaluate the larger global
fuel. The optimality statement concerns the event quotient,
not the sharpness of subsequent signed or finite inequalities.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Lexicon (drift liveDelta mark)
open Pigment.Prism (tree)

variable {s : State} {W a n d N : Nat}

theorem cutoff (hW : 0<W) : Q W<d ↔ ∀ x∈tree W, duration d x<d := by
  constructor
  · intro h x hx
    have hl : reach W x≤Q W := lower W hx
    rw [stable hW hx]
    omega
  · intro h
    obtain ⟨x,hx,he⟩ := maximum W
    have ht := h x hx
    rw [stable hW hx,he] at ht
    omega

theorem certificate (hW : 0<W) (hd : 0<d) :
    Prices W d ↔ (tree W).all (fun x => decide (duration d x<d))=true := by
  rw [optimal hW hd]
  change Q W<d ↔ _
  rw [cutoff hW]
  simp

theorem long (hW : 0<W) : n≤Q W ↔ ∃ x∈tree W, duration n x=n := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := maximum W
    exact ⟨x,hx,by rw [stable hW hx,he,Nat.min_eq_left h]⟩
  · rintro ⟨x,hx,he⟩
    have hl : reach W x≤Q W := lower W hx
    rw [stable hW hx] at he
    omega

theorem snapshots (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) :
    ((List.range (n+1)).map (fun i => readSuffix s W (a+i))).Nodup ∧
      n+1≤price W :=
  ⟨TwoWay.distinct hW ha hz (N:=n) (k:=0) (Nat.le_refl _),
    Nat.succ_le_succ (bounded hW ha hz)⟩

theorem signed (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/price W : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/price W : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n := by
  have hb := event_bound s hW ha n
  have hh := Lexicon.flux s hW a n
  omega

theorem accounted (f : FiniteState) (hf : f.black.Nodup) (hW : 0<W)
    (ha : W≤a) (n : Nat) :
    ((f.run a).black.length : Int) + liveDelta f.toState W a n +
      (n/price W : Nat) - 2*missCount f.toState W a n ≤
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
    (A.length : Int) + liveDelta s W a n + (n/price W : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := accounted f hf hW ha n
  rwa [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at ht

theorem finite_prefix (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (hN : W≤N) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s W).board p=true)
    (eB : ∀ p, p∈B ↔ (run s N).board p=true) :
    (A.length : Int) - W + ((N-W)/price W : Nat) -
      2*missCount s W W (N-W) ≤ (B.length : Int) := by
  have he : ∀ p, p∈B ↔ (run s (W+(N-W))).board p=true := by
    rwa [Nat.add_sub_of_le hN]
  have ht := finite s hs hW (Nat.le_refl W) (N-W) A B hA hB eA he
  have := cacheLive_length_le s W W
  unfold liveDelta at ht
  omega

end LangtonsAnt.BlackCountBound.Sluice.Exact
