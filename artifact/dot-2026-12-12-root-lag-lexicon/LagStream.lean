import LagSmall

/-!
# Pair the width-W miss stream with its delayed evictions

For r=W mod 4 and V=W−r, an n-transition miss window is paired
with n evictions starting r transitions later. To use exactly
the same window for both counters, keep the common n−r terms.
Only the black streams are counted here.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open Lexicon (mark count drift liveDelta Covers)

def paired (s : State) (W a n : Nat) :=
  missCount s W a n + evictionCount s W (a+W%4) n

variable {s : State} {W a n : Nat} {D : List (List Bool)}

theorem pair_zero (hW : 0<W) (hz : round W=0) (s : State) (a n : Nat) :
    paired s W a n=(n:Int) := by
  have hu : W<4 := by unfold round at hz;omega
  rw [paired,Nat.mod_eq_of_lt hu,small_pair hW hu]

theorem delay (hp : 0<round W) (ha : round W≤a) (s : State) (n : Nat) :
    evictionCount s W (a+W%4) n=evictionCount s (round W) a n := by
  have ht := evictions hp (clip W).1 (Nat.mod_lt W (by decide : 0<4)) ha s n
  rwa [(clip W).2] at ht

theorem pair_pos (hp : 0<round W) (ha : round W≤a) (s : State) (n : Nat) :
    paired s W a n=(mark s (round W) a n : Int) := by
  rw [paired,delay hp ha,round_misses s W,Lexicon.events]

theorem pair_bound (hW : 0<W) (ha : round W≤a) (h : Covers s (round W) a n D) :
    ((n/D.length : Nat) : Int) ≤ paired s W a n := by
  by_cases hp : 0<round W
  · rw [pair_pos hp ha]
    exact Int.ofNat_le.mpr (Lexicon.bound hp ha h)
  · rw [pair_zero hW (by omega)]
    exact Int.ofNat_le.mpr (Nat.div_le_self _ _)

theorem global_pair (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    ((n/count (round W) : Nat) : Int) ≤ paired s W a n :=
  pair_bound hW ha (Lexicon.all_words _ _ _ _)

theorem trim (s : State) (W a n : Nat) :
    paired s W a (n-W%4) ≤ missCount s W a n+evictionCount s W a n := by
  by_cases he : W%4≤n
  · let r := W%4
    let k := n-r
    have hm : 0≤missCount s W (a+k) r :=
      sumFrom_nonneg (fun i => by unfold bitInt;split <;> decide) _ _
    have hv : 0≤evictionCount s W a r :=
      sumFrom_nonneg (fun i => Int.natCast_nonneg _) _ _
    have h₀ : missCount s W a n=missCount s W a k+missCount s W (a+k) r := by
      unfold missCount
      rw [←sumFrom_add,show k+r=n by unfold k r;omega]
    have h₁ : evictionCount s W a n=evictionCount s W a r+evictionCount s W (a+r) k := by
      unfold evictionCount
      rw [←sumFrom_add,show r+k=n by unfold k r;omega]
    change missCount s W a k+evictionCount s W (a+r) k ≤ _
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : n≤W%4),←sumFrom_eventMass]
    exact sumFrom_nonneg (eventMass_nonneg s W) _ _

theorem common (hW : 0<W) (ha : round W≤a)
    (h : Covers s (round W) a (n-W%4) D) :
    (((n-W%4)/D.length : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  Int.le_trans (pair_bound hW ha h) (trim _ _ _ _)

theorem same_window (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    (((n-W%4)/count (round W) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  common hW ha (Lexicon.all_words _ _ _ _)

end LangtonsAnt.BlackCountBound.Lag
