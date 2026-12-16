import QuietPairSaving

/-!
# Hamming reconstruction under a cap on both endpoints together

n and k are fixed publicly. The decoder receives only the left
endpoint distance H, one ordinal, and the relative time i. The
right endpoint distance is constrained by H+H'≤k, not disclosed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open HueMarks (cost)
open XorArea (support)

def Joint (n k K : Nat) :=
  ∃ d : Nat → Nat → Nat → Nat, ∀ (s : State) (a : Nat),
    cost s a+cost s (a+n)≤k → ∃ v<K, ∀ i, i≤n → d (cost s a) v i=cost s (a+i)

variable {n k K b : Nat}

theorem generic (h : size n k≤K) : Joint n k K := by
  refine ⟨fun H => answer H n k,?_⟩
  intro s a hs
  obtain ⟨v,hv,he,_⟩ := shared hs
  exact ⟨v,Nat.lt_of_lt_of_le hv h,he⟩

theorem bracket (h : 7*k+5*b≤2*n) : Joint n k (2^(n-1-b)) :=
  generic (allocation h)

theorem coupled_bits (h : 7*k≤2*n) : Joint n k (2^bits n k) :=
  generic (compressed h)

theorem quarter (n : Nat) : Joint n (n/4) (2^(n-1-n/20)) :=
  bracket (by omega)

theorem identical (n : Nat) : Joint n 0 (2^(n-1-2*n/5)) :=
  bracket (by omega)

theorem all_queries {s : State} {a : Nat} (h : 7*k+5*b≤2*n)
    (hs : cost s a+cost s (a+n)≤k) :
    ∃ v<2^(n-1-b), (∀ i, i≤n → answer (cost s a) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := by
  obtain ⟨v,hv,ht⟩ := shared hs
  exact ⟨v,Nat.lt_of_lt_of_le hv (allocation h),ht⟩

end LangtonsAnt.BlackCountBound.Sluice.HuePair
