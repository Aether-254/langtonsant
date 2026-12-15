import LatchPower
import LatchInverse

/-!
# A uniform mean-growth scale from radius seven

With L = floor(log₂(floor(log₂ n))), use the largest of five
affine lower levels (truncated at zero and rounded down) and
the seven direct finite-radius thresholds. Rational arithmetic
certifies all slopes using the same upper root 1.2320547.
-/
namespace LangtonsAnt.Hamming.Latch

def direct (n : Nat) :=
  max (grant 1 3 n) (max (grant 2 416 n) (max (grant 3 10600 n)
    (max (grant 4 1237248 n) (max (grant 5 2310492296 n)
      (max (grant 6 4140402194944 n) (grant 7 7189549636383720 n))))))

theorem direct_sparse (n : Nat) : Sparse n (direct n) :=
  sparse_max (grant_sparse one_three n) (sparse_max (grant_sparse Rails.radius_two n)
    (sparse_max (grant_sparse Rails.radius_three n) (sparse_max (grant_sparse four_bound n)
      (sparse_max (grant_sparse five_bound n) (sparse_max (grant_sparse six_bound n)
        (grant_sparse seven_bound n))))))

private theorem slope (n K q d E : Nat) (hq : 0 < q) (hd : 0 < d) (hk : 81 ≤ K)
    (hm : (12320547*(K+1)^2)^q ≤ 2^d * (10000000*K^2)^q)
    (hn : (K^2)^q ≤ 2^E * 32^q) : Sparse n (affine q d E n) := by
  have hp : 32*(53+5) ≤ K^2 :=
    Nat.le_trans (show 32*(53+5) ≤ 81^2 by decide) (Nat.pow_le_pow_left hk 2)
  apply affine_sparse seed (p:=53) (by decide) hq hd
  exact cutoff_power (a:=12320547) (b:=10000000) (by decide) (by decide) (by decide +kernel)
    hk hp hm hn

theorem triple (n : Nat) : Sparse n (3*(n.log2).log2-24) := by
  simpa only [affine,Nat.div_one] using
    slope n 89 3 1 24 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem steep (n : Nat) : Sparse n ((93*(n.log2).log2-2939)/28) :=
  slope n 322049 93 28 2939 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def level (n : Nat) :=
  max (direct n) (max (3*(n.log2).log2-24) (max (affine 13 4 163 n)
    (max (affine 33 10 530 n) (max (affine 83 25 1967 n) (affine 93 28 2939 n)))))

theorem level_sparse (n : Nat) : Sparse n (level n) :=
  sparse_max (direct_sparse n) (sparse_max (triple n)
    (sparse_max (slope n 435 13 4 163 (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel))
      (sparse_max (slope n 1469 33 10 530 (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel))
        (sparse_max (slope n 20832 83 25 1967 (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel)) (steep n)))))

end LangtonsAnt.Hamming.Latch
