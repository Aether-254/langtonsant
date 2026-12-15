import LagDelay

/-!
# Widths one through three

Every black read misses. Every white read becomes a black
eviction precisely W transitions later. Thus the paired streams
have exact total n, even if the initial cache was not full.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open Lexicon (drift)

variable {s : State} {W a n : Nat}

theorem shallow (hu : W<4) (s : State) (j : Nat) :
    cacheMissBit s W j=readColor s j := by
  have he : round W=0 := by unfold round;omega
  rw [rounded,he]
  have hh : (run s j).pos∉recentCells s 0 j := by
    intro h
    obtain ⟨k,hk,ht,_⟩ := (mem_recentCells _ _ _ _).mp h
    omega
  simp [cacheMissBit,hh]

theorem old_bit (hu : W<4) (s : State) (j : Nat) :
    (run s (j+W+1)).board (run s j).pos = !(readColor s j) := by
  have ht := color (V:=0) (by decide) hu s j
  rw [Nat.zero_add,Nat.add_zero,run_succ s j] at ht
  simpa only [readColor,step,flip_same] using ht

theorem lone (hW : 0<W) (hu : W<4) (s : State) (j : Nat) :
    bitInt (cacheMissBit s W j) + ((cacheEviction s W (j+W)).length : Int) = 1 := by
  rw [shallow hu]
  have he := departure s hW j (run s j).pos
  rw [old_bit hu] at he
  have hn : ∀ k, j<k → k≤j+W → (run s k).pos≠(run s j).pos := by
    intro k hi hh he
    have := multiples he.symm (Nat.le_of_lt hi)
    omega
  cases hb : readColor s j with
  | false =>
    rw [hb] at he
    have hx := List.length_pos_of_mem (he.mpr ⟨rfl,rfl,hn⟩)
    have ht := cacheEviction_length_le_one s W (j+W)
    change 0+_ = _
    omega
  | true =>
    have hz : cacheEviction s W (j+W)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have ht := cacheEviction_position s W (j+W) p hp
      rw [Nat.add_sub_cancel] at ht
      subst p
      have := (he.mp hp).2.1
      rw [hb] at this
      contradiction
    rw [hz]
    rfl

theorem small_pair (hW : 0<W) (hu : W<4) (s : State) (a n : Nat) :
    missCount s W a n+evictionCount s W (a+W) n=(n:Int) := by
  unfold missCount evictionCount
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFrom,sumFrom,show a+W+n=a+n+W by omega]
    have ht := lone hW hu s (a+n)
    omega

theorem small_turns (hu : W<4) (s : State) (a n : Nat) :
    drift s a n+2*missCount s W a n=(n:Int) := by
  have he : drift s a n = sumFrom (fun i => turnMass (readColor s i)) a n := by
    simp only [drift,sumFrom_eq_range,turnMass_eq_turnSign,wordGrowthInt_eq_sum_turnSign,
      readColor,run_add]
  rw [he,missCount]
  clear he
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFrom,sumFrom,shallow hu]
    have hb (b : Bool) : turnMass b + 2*bitInt b=1 := by cases b <;> decide
    have := hb (readColor s (a+n))
    omega

end LangtonsAnt.BlackCountBound.Lag
