import QuietCredit

/-!
# Exact pricing with no minimum starting time

The unshifted optimal denominator Q+1 remains sufficient even
during startup. Retaining the exact live change makes the signed
and finite population forms equivalent to event pricing. Thus
the optimal startup credit applies to those forms too.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Lexicon (mark drift liveDelta)
open Exact (price)

def All (W d : Nat) := ∀ a, Prices W a d 0

def Population (W a d c : Nat) :=
  ∀ f : FiniteState, f.black.Nodup → ∀ n,
    ((f.run a).black.length : Int) + liveDelta f.toState W a n +
      ((n+c)/d : Nat) - 2*missCount f.toState W a n ≤
      ((f.run (a+n)).black.length : Int)

variable {s : State} {W a n d c : Nat}

theorem all_optimal (hW : 0<W) (hd : 0<d) : All W d ↔ price W≤d := by
  constructor
  · intro h
    have ht := necessary hW hd (h W)
    rw [Nat.zero_add,filled (Nat.le_refl W)] at ht
    exact ht
  · intro hh a
    apply sufficient hW hh
    have hu := uniform hW a
    unfold price at hh
    omega

theorem signed_iff (s : State) (hW : 0<W) (a n : Nat) (K : Int) :
    (K+liveDelta s W a n ≤ drift s a n+2*missCount s W a n) ↔
      K ≤ missCount s W a n+evictionCount s W a n := by
  have hh := Lexicon.flux s hW a n
  omega

theorem signed (s : State) (hW : 0<W) (a n : Nat) :
    (((n+credit W a)/price W : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      (((n+credit W a)/price W : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n := by
  have hb := credited s hW a n
  have hh := Lexicon.flux s hW a n
  omega

theorem accounted_iff (f : FiniteState) (hf : f.black.Nodup) (hW : 0<W)
    (a n : Nat) (K : Int) :
    (((f.run a).black.length : Int) + liveDelta f.toState W a n +
      K - 2*missCount f.toState W a n ≤ ((f.run (a+n)).black.length : Int)) ↔
    K ≤ missCount f.toState W a n+evictionCount f.toState W a n := by
  have hb := black_cache_balance f hf hW a n
  unfold liveDelta
  omega

theorem population_optimal (hW : 0<W) (hd : price W≤d) :
    Population W a d c ↔ c+peak W a<d := by
  constructor
  · intro h
    obtain ⟨f,hf,_,_,_,hz⟩ := witness hW a
    have ht := (accounted_iff f hf hW a (peak W a) _).mp (h f hf _)
    rw [←Lexicon.events,hz] at ht
    have hp : 0<d := Nat.lt_of_lt_of_le (Nat.succ_pos _) hd
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (by omega : (peak W a+c)/d<1)
    rw [Nat.one_mul] at hh
    omega
  · intro hh f hf n
    exact (accounted_iff f hf hW _ _ _).mpr (sufficient hW hd hh f.toState _)

theorem population_credit (hW : 0<W) :
    Population W a (price W) c ↔ c≤credit W a :=
  (population_optimal hW (Nat.le_refl _)).trans
    ((optimal hW (Nat.le_refl _)).symm.trans (exact_credit hW))

theorem board (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (a n : Nat) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s W a n + ((n+credit W a)/price W : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := (population_credit (a:=a) hW).mpr (Nat.le_refl _) f hf n
  rwa [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at ht

theorem first_live (s : State) (W : Nat) : cacheLive s W 0=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨i,hi,_⟩ := (mem_recentCells _ _ _ _).mp ((mem_cacheLive _ _ _ _).mp hp).1
  omega

theorem prefix_bound (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (n : Nat) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ s.board p=true)
    (eB : ∀ p, p∈B ↔ (run s n).board p=true) :
    (A.length : Int) + (cacheLive s W n).length + ((n+credit W 0)/price W : Nat) -
      2*missCount s W 0 n ≤ (B.length : Int) := by
  have ht := board s hs hW 0 n A B hA hB eA (by rwa [Nat.zero_add])
  rwa [liveDelta,Nat.zero_add,first_live,List.length_nil,Int.natCast_zero,Int.sub_zero] at ht

end LangtonsAnt.BlackCountBound.Sluice.Start
