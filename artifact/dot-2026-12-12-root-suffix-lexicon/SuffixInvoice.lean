import SuffixEpoch

/-!
# Every covering suffix dictionary yields an event denominator

D must contain the actual length-W suffixes at snapshot times
a,…,a+n inclusive. The counters in the bound count transitions
at a,…,a+n−1 only. D may be chosen after the window; the least
cardinality cover is the duplicate-free observed vocabulary.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

def Covers (s : State) (W a n : Nat) (D : List (List Bool)) :=
  ∀ i≤n, readSuffix s W (a+i)∈D

def seen (s : State) (W a n : Nat) :=
  unique ((List.range (n+1)).map (fun i => readSuffix s W (a+i)))

def grid (D : List (List Bool)) (N : Nat) :=
  D.flatMap (fun w => (List.range (N+1)).map (fun i => (w,i)))

variable {s : State} {W a i n N : Nat} {D : List (List Bool)} {w : List Bool}

theorem seen_iff : w∈seen s W a n ↔ ∃ i≤n, readSuffix s W (a+i)=w := by
  simp only [seen,mem_unique,List.mem_map,List.mem_range,Nat.lt_succ_iff]

theorem observed (s : State) (W a n : Nat) : Covers s W a n (seen s W a n) :=
  fun i hi => seen_iff.mpr ⟨i,hi,rfl⟩

theorem least (h : Covers s W a n D) : (seen s W a n).length≤D.length := by
  apply (nodup_unique _).length_le_of_subset
  intro p hp
  obtain ⟨i,hi,rfl⟩ := seen_iff.mp hp
  exact h i hi

theorem size (D : List (List Bool)) (N : Nat) :
    (grid D N).length=(N+1)*D.length := by
  induction D with
  | nil => simp [grid]
  | cons d D ih =>
    rw [grid,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact congrArg (·+(N+1)) ih

theorem included (h : Covers s W a n D) :
    (List.range (n+1)).map (label s W a) ⊆ grid D (mark s W a n) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have he := Nat.le_of_lt_succ (List.mem_range.mp hi)
  apply List.mem_flatMap.mpr
  exact ⟨_,h i he,List.mem_map.mpr ⟨_,List.mem_range.mpr
    (Nat.lt_succ_of_le (mono s W a he)),rfl⟩⟩

theorem tally (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    n+1≤(mark s W a n+1)*D.length := by
  have ht := (distinct s hW ha n).length_le_of_subset (included h)
  rwa [List.length_map,List.length_range,size] at ht

theorem bound (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    n/D.length≤mark s W a n := by
  have hp := List.length_pos_of_mem (h 0 (Nat.zero_le _))
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (tally hW ha h))

theorem dictionary (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    ((n/D.length : Nat) : Int) ≤ missCount s W a n + evictionCount s W a n := by
  rw [←events]
  exact Int.ofNat_le.mpr (bound hW ha h)

theorem from_size (hW : 0<W) (ha : W≤a) (h : Covers s W a n D)
    (hl : D.length≤N) :
    ((n/N : Nat) : Int) ≤ missCount s W a n + evictionCount s W a n := by
  have hp := List.length_pos_of_mem (h 0 (Nat.zero_le _))
  exact Int.le_trans (Int.ofNat_le.mpr (Nat.div_le_div_left hl hp)) (dictionary hW ha h)

theorem local_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/(seen s W a n).length : Nat) : Int) ≤
      missCount s W a n + evictionCount s W a n :=
  dictionary hW ha (observed _ _ _ _)

end LangtonsAnt.BlackCountBound.Lexicon
