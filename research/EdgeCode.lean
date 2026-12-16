import EdgeSlots
import FreshMultiset

/-!
Complete replays cannot be proper prefixes of one another. Complete each
entry list to a *fixed* multiset, then count its permutations. There is no
need to encode the point where padding starts.
-/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip

def lane (k : Nat) := 2+2*k
def channels := (List.range 7).map lane
def capacityFor (rate : Nat → Nat) (j : Nat) := rate (j/2-1)
def capacity := capacityFor costAt

theorem lane_mark (k : Nat) : Fresh.mark 0 (lane k) = 3+2*(k:Int) := by
  unfold Fresh.mark lane
  omega

theorem lane_capacity_for (rate : Nat → Nat) (k : Nat) : capacityFor rate (lane k) = rate k := by
  unfold capacityFor lane
  congr 1
  omega

theorem lane_capacity (k : Nat) : capacity (lane k) = costAt k := lane_capacity_for costAt k

theorem distinct : channels.Nodup := by decide +kernel

def limitFor (rate : Nat → Nat) := Fresh.permutations channels (capacityFor rate)

noncomputable def catalogueFor (rate : Nat → Nat) :=
  Fresh.filled channels 0 (capacityFor rate) (Fresh.mass channels (capacityFor rate))

theorem catalogueFor_length (rate : Nat → Nat) : (catalogueFor rate).length = limitFor rate :=
  Fresh.filled_length _ _ _ distinct

theorem pad_for {rate : Nat → Nat} {seq : List Int}
    (hs : ∀ x ∈ seq, ∃ k : Nat, k < 7 ∧ x=3+2*(k:Int))
    (hq : ∀ k : Nat, k < 7 → seq.count (3+2*(k:Int)) ≤ rate k) :
    ∃ tail, seq ++ tail ∈ catalogueFor rate := by
  apply Fresh.pad distinct
  · intro x hx
    obtain ⟨k,hk,h⟩ := hs x hx
    exact ⟨lane k,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,h.trans (lane_mark k).symm⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  rw [lane_mark,lane_capacity_for]
  exact hq k (List.mem_range.mp hk)

def limit := limitFor costAt
noncomputable def catalogue := catalogueFor costAt

theorem catalogue_length : catalogue.length = limit := catalogueFor_length costAt

theorem pad {seq : List Int}
    (hs : ∀ x ∈ seq, ∃ k : Nat, k < 7 ∧ x=3+2*(k:Int))
    (hq : ∀ k : Nat, k < 7 → seq.count (3+2*(k:Int)) ≤ costAt k) :
    ∃ tail, seq ++ tail ∈ catalogue := pad_for hs hq

set_option maxRecDepth 4096 in
theorem limit_size : 2^264 < limit ∧ limit+18 < 2^265 := by decide +kernel

#print axioms catalogue_length
#print axioms pad
#print axioms limit_size
end LangtonsAnt.Oblique.Flow
