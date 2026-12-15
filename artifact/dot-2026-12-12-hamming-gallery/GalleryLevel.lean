import GalleryThreshold

/-!
# Explicit bit budget and distortion levels

If w levels of log₂ log₂ n are spent on the index, a single library
of 2^(247·2^w−58) possible boards is allowed for the whole window.
In particular even w=0 allows a 189-bit index at each time.
-/
namespace LangtonsAnt.Hamming.Gallery
open Latch

def allowance (w : Nat) := 2^w*247 - 58

theorem fits (w : Nat) : 2^w ≤ allowance w := by
  have : 0 < 2^w := Nat.pow_pos (by decide)
  unfold allowance
  omega

private theorem slope (w n K q d E : Nat) (hq : 0 < q) (hd : 0 < d) (hk : 89 ≤ K)
    (hm : (12320547*(K+1)^2)^q ≤ 2^d * (10000000*K^2)^q)
    (hn : (K^2)^q ≤ 2^E * 32^q) : Thin (allowance w) n (threshold w q d E n) := by
  have hp : 32*(242+5) ≤ K^2 :=
    Nat.le_trans (show 32*(242+5) ≤ 89^2 by decide) (Nat.pow_le_pow_left hk 2)
  have hb : 53+5+allowance w ≤ 2^w*(242+5) := by
    have : 0 < 2^w := Nat.pow_pos (by decide)
    unfold allowance
    omega
  apply threshold_thin seed (p:=53) (H:=242) (by decide) hb hq hd
  exact cutoff_power (a:=12320547) (b:=10000000) (by decide) (by decide) (by decide +kernel)
    (by omega) hp hm hn

theorem triple (w n : Nat) : Thin (allowance w) n (3*((n.log2).log2-w)-24) := by
  simpa only [threshold,Nat.div_one] using
    slope w n 89 3 1 24 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem steep (w n : Nat) : Thin (allowance w) n ((93*((n.log2).log2-w)-2939)/28) :=
  slope w n 322049 93 28 2939 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def level (w n : Nat) :=
  max (3*((n.log2).log2-w)-24) (max (threshold w 13 4 163 n)
    (max (threshold w 33 10 530 n) (max (threshold w 83 25 1967 n) (threshold w 93 28 2939 n))))

theorem level_thin (w n : Nat) : Thin (allowance w) n (level w n) :=
  thin_max (triple w n)
    (thin_max (slope w n 435 13 4 163 (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel))
      (thin_max (slope w n 1469 33 10 530 (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel))
        (thin_max (slope w n 20832 83 25 1967 (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel)) (steep w n))))

theorem downsize {m M n k : Nat} (h : Thin M n k) (hm : m ≤ M) :
    Thin m n k := fun cs hc => h cs (Nat.le_trans hc (Nat.pow_le_pow_right (by decide) hm))

/-- Spending half the double-log scale, the library can already have
2^(2^floor(L/2)) entries for L = floor(log₂(floor(log₂ n))). -/
theorem half (n : Nat) :
    Thin (2^((n.log2).log2/2)) n (level ((n.log2).log2/2) n) :=
  downsize (level_thin _ _) (fits _)

end LangtonsAnt.Hamming.Gallery
