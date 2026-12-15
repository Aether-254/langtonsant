import SluiceClock

/-!
# The observed quiet-transition dictionary

The observed vocabulary has no duplicates and is the smallest
cover for this window. When there are no quiet transitions it
is empty, and the denominator is 1. The final snapshot is not
counted as an observed quiet transition.
-/

namespace LangtonsAnt.BlackCountBound.Sluice

def quietTimes (s : State) (W a n : Nat) :=
  (List.range n).filter (fun i => decide
    (cacheMissBit s W (a+i)=false ∧ cacheEviction s W (a+i)=[]))

def observed (s : State) (W a n : Nat) :=
  unique ((quietTimes s W a n).map (fun i => readSuffix s W (a+i)))

variable {s : State} {W a n i : Nat} {D : List (List Bool)} {x : List Bool}

theorem quiet_iff : i∈quietTimes s W a n ↔
    i<n ∧ cacheMissBit s W (a+i)=false ∧ cacheEviction s W (a+i)=[] := by
  simp [quietTimes]

theorem seen_iff : x∈observed s W a n ↔
    ∃ i<n, cacheMissBit s W (a+i)=false ∧ cacheEviction s W (a+i)=[] ∧
      readSuffix s W (a+i)=x := by
  simp only [observed,mem_unique,List.mem_map,quiet_iff,and_assoc]

theorem realized (s : State) (W a n : Nat) :
    Covers s W a n (observed s W a n) :=
  fun i hi hm he => seen_iff.mpr ⟨i,hi,hm,he,rfl⟩

theorem least (h : Covers s W a n D) : (observed s W a n).length≤D.length := by
  apply (nodup_unique _).length_le_of_subset
  intro x hx
  obtain ⟨i,hi,hm,he,rfl⟩ := seen_iff.mp hx
  exact h i hi hm he

theorem observed_size (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    (observed s W a n).length+1≤denominator W :=
  Nat.succ_le_succ (least (cover s hW ha n))

theorem local_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/((observed s W a n).length+1) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  dictionary hW ha (realized _ _ _ _)

theorem silent (hW : 0<W) (ha : W≤a) (h : Covers s W a n D)
    (he : missCount s W a n+evictionCount s W a n=0) : n≤D.length := by
  rw [←Lexicon.events] at he
  have hz : Lexicon.mark s W a n=0 := by omega
  have ht := tally hW ha h
  rw [hz,Nat.zero_add,Nat.one_mul] at ht
  exact Nat.le_of_succ_le_succ ht

theorem deadline (hW : 0<W) (ha : W≤a)
    (he : missCount s W a n+evictionCount s W a n=0) :
    2*n+Lexicon.count (W+1) ≤ 3*Lexicon.count W := by
  have := silent hW ha (cover s hW ha n) he
  have hs := size hW
  unfold denominator at hs
  omega

end LangtonsAnt.BlackCountBound.Sluice
