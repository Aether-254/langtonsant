import SluiceSave

/-!
# A closed denominator with an explicit exponential discount

Use the smaller of the binary and CALYX upper estimates for the
language size, and the larger of two lower estimates on the
number of omitted keys. This requires no read tree evaluation.
The resulting number is an upper bound for D, not its value.
-/

namespace LangtonsAnt.BlackCountBound.Sluice

def ceilRate (W : Nat) := (61*1501^W + (80*1000^W-1))/(80*1000^W)
def saved (W : Nat) := max (2^((W+1)/2)) (ceilRate W)
def ceiling (W : Nat) := min (2^W) (Lexicon.geometric W)
def simple (W : Nat) := ceiling W + 1 - saved W

variable {W a : Nat}

theorem slots (W : Nat) :
    denominator W+(half W true).length=Lexicon.count W+1 := by
  have h := ledger_size W
  unfold denominator
  omega

theorem one :
    Lexicon.count 1=2 ∧ denominator 1=2 := by
  have hi := Bridge.one
  have hl : (fertile 1).length ≤ Lexicon.count 1 := List.length_filter_le _ _
  have hd := doubled (W:=1) (by decide)
  have hm : Lexicon.count 1 ≤ 2 := Lexicon.binary _
  have hs := slots 1
  omega

theorem ceil_le (hW : 2≤W) : ceilRate W ≤ (half W true).length := by
  have h := Bridge.growing hW
  have hp : 0<80*1000^W := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [Nat.mul_comm (80*1000^W)] at h
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul (half W true).length]
  omega

theorem estimate (hW : 2≤W) : saved W ≤ (half W true).length :=
  Nat.max_le.mpr ⟨Bridge.power hW,ceil_le hW⟩

theorem lower (hW : 2≤W) : 2 ≤ saved W := by
  have hp : 2^1≤2^((W+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans hp (Nat.le_max_left _ _)

theorem upper (W : Nat) : Lexicon.count W ≤ ceiling W :=
  Nat.le_min.mpr ⟨Lexicon.binary _,Lexicon.priced _⟩

theorem proper (hW : 2≤W) : denominator W < Lexicon.count W := by
  have := slots W
  have h := Bridge.more hW
  omega

theorem exact_saving (hW : 2≤W) :
    denominator W+saved W ≤ Lexicon.count W+1 := by
  rw [←slots]
  exact Nat.add_le_add_left (estimate hW) _

theorem simple_saving (hW : 2≤W) :
    denominator W ≤ simple W ∧ simple W+saved W=ceiling W+1 ∧ simple W<ceiling W := by
  have h := exact_saving hW
  have hp := positive W
  have ht := lower hW
  have hu := upper W
  unfold simple
  omega

theorem improved (hW : 0<W) : denominator W ≤ Lexicon.count W := by
  by_cases h : W=1
  · rw [h,one.1,one.2]
    exact Nat.le_refl _
  exact Nat.le_of_lt (proper (by omega))

theorem simple_bound (s : State) (hW : 2≤W) (ha : W≤a) (n : Nat) :
    ((n/simple W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  have hb : n/simple W≤n/denominator W := Nat.div_le_div_left (simple_saving hW).1 (positive W)
  exact Int.le_trans (Int.ofNat_le.mpr hb) (event_bound s (by omega) ha n)

end LangtonsAnt.BlackCountBound.Sluice
