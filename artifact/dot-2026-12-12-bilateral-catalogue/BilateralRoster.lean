import BilateralCode

/-!
# Candidate catalogue of compatible times

Encode a pair as 104 times the forward phase plus the reversed phase.
The entries run in increasing order. The large bitset is evaluated
from this list, not supplied as an assumption.
-/
namespace LangtonsAnt.Bilateral.Plate

def roster : List Nat :=
  [
    68,74,77,103,106,171,181,184,186,206,209,284,
    286,287,289,389,392,492,495,595,598,807,5172,5175,
    5275,5278,5378,5381,5481,5484,5584,5687,5790,5893,5996,6099,
    6202,6305,6408,6511,6614,6717,6820,6923,6969,7026,7044,7047,
    7049,7072,7129,7145,7147,7148,7150,7232,7248,7250,7253,7279,
    7335,7351,7357,7360,7362,7382,7438,7454,7460,7463,7465,7541,
    7557,7563,7566,7644,7660,7666,7669,7696,7747,7765,7769,7771,
    7772,7774,7805,7850,7868,7872,7874,7877,7903,7906,7908,7953,
    7956,7971,7972,7975,7978,7981,7984,7986,8006,8008,8009,8011,
    8059,8077,8078,8081,8083,8084,8086,8087,8089,8114,8117,8162,
    8180,8184,8186,8189,8192,8215,8218,8220,8223,8265,8283,8287,
    8293,8296,8298,8313,8318,8321,8323,8390,8396,8398,8399,8401,
    8403,8426,8491,8495,8501,8504,8506,8526,8529,8598,8604,8607,
    8609,8712,10167,10609,10678,10684,10687,10689,10712,10781,10787,10790]

def encode : List Nat → Nat
  | [] => 0
  | x::l => 2^x ||| encode l

def listed (i j : Nat) := (encode roster).testBit (104*i+j)=true

instance (i j : Nat) : Decidable (listed i j) := by unfold listed;infer_instance

theorem encode_iff (l : List Nat) (k : Nat) :
    (encode l).testBit k=true ↔ k ∈ l := by
  induction l with
  | nil => simp [encode]
  | cons p l ih =>
    rw [encode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_iff,
      ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem listed_iff (i j : Nat) : listed i j ↔ 104*i+j ∈ roster := encode_iff _ _

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem size : roster.length=168 ∧ roster.Nodup ∧ ∀ k ∈ roster, k<104*104 := by
  decide +kernel

/-- A subrectangle of the exhaustive two-way catalogue check. -/
def Aligned (a m : Nat) :=
  ∀ i : Fin m, ∀ j : Fin 104, matchBits (a+i.val) j.val ↔ listed (a+i.val) j.val

instance (a m : Nat) : Decidable (Aligned a m) := by unfold Aligned;infer_instance

end LangtonsAnt.Bilateral.Plate
