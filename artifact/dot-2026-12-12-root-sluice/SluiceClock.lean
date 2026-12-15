import SluiceTrim

/-!
# A dictionary only for transitions without black events

For each i=0,…,n, stamp the key by black misses plus evictions
in [a,a+i). At i=n and immediately before any transition with
an event, replace the suffix by []. These substitutions still
give an injection, since of any two equal-stamped snapshots
only the later one could have been replaced. Thus only the
quiet transitions of [a,a+n) need a dictionary entry.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open Lexicon (mark grid)

def Covers (s : State) (W a n : Nat) (D : List (List Bool)) :=
  ∀ i<n, cacheMissBit s W (a+i)=false → cacheEviction s W (a+i)=[] →
    readSuffix s W (a+i)∈D

def key (s : State) (W a n i : Nat) : List Bool :=
  if i<n ∧ mark s W a i=mark s W a (i+1) then readSuffix s W (a+i) else []

def stamp (s : State) (W a n i : Nat) :=
  (key s W a n i,mark s W a i)

variable {s : State} {W a i j n : Nat} {D : List (List Bool)}

theorem quiet (he : mark s W a i=mark s W a (i+1)) :
    cacheMissBit s W (a+i)=false ∧ cacheEviction s W (a+i)=[] := by
  rw [Lexicon.split] at he
  have hz : mark s W (a+i) 1=0 := by omega
  exact Lexicon.empty (a:=a+i) (i:=0) hz (Nat.zero_lt_succ 0)

theorem real (hW : 0<W) (s : State) (t : Nat) : readSuffix s W t≠[] := by
  intro hn
  have ht := Pigment.Prism.width (Lexicon.physical s W t)
  rw [hn,List.length_nil] at ht
  omega

theorem strict (hW : 0<W) (ha : W≤a) (hij : i<j) (hj : j≤n) :
    stamp s W a n i≠stamp s W a n j := by
  intro he
  have hm : mark s W a i=mark s W a j := congrArg Prod.snd he
  have hk : key s W a n i=key s W a n j := congrArg Prod.fst he
  have hq : mark s W a i=mark s W a (i+1) :=
    Nat.le_antisymm (Lexicon.mono s W a (Nat.le_succ _))
      (Nat.le_trans (Lexicon.mono s W a hij) (Nat.le_of_eq hm.symm))
  rw [key,ite_eq_left ⟨Nat.lt_of_lt_of_le hij hj,hq⟩,key] at hk
  split at hk
  · exact Lexicon.strict s hW ha hij (Prod.ext hk hm)
  · exact real hW s _ hk

theorem stamped (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((List.range (n+1)).map (stamp s W a n)).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj h he
  have hu := List.mem_range.mp hi
  have hv := List.mem_range.mp hj
  rcases Nat.lt_or_gt_of_ne h with hl|hg
  · exact strict hW ha hl (by omega) he
  · exact strict hW ha hg (by omega) he.symm

theorem included (h : Covers s W a n D) :
    (List.range (n+1)).map (stamp s W a n) ⊆ grid ([]::D) (mark s W a n) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have he := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hm : key s W a n i∈[]::D := by
    unfold key
    split
    · next hq =>
      obtain ⟨hb,hr⟩ := quiet hq.2
      exact List.mem_cons_of_mem _ (h i hq.1 hb hr)
    · exact List.mem_cons_self
  exact List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨_,List.mem_range.mpr
    (Nat.lt_succ_of_le (Lexicon.mono s W a he)),rfl⟩⟩

theorem tally (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    n+1≤(mark s W a n+1)*(D.length+1) := by
  have ht := (stamped s hW ha n).length_le_of_subset (included h)
  rwa [List.length_map,List.length_range,Lexicon.size,List.length_cons] at ht

theorem dictionary (hW : 0<W) (ha : W≤a) (h : Covers s W a n D) :
    ((n/(D.length+1) : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  rw [←Lexicon.events]
  exact Int.ofNat_le.mpr (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (tally hW ha h)))

theorem cover (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    Covers s W a n (kept W) := by
  intro i _ hm he
  refine keep_iff.mpr ⟨Lexicon.physical _ _ _,?_⟩
  intro hx
  rcases triggers hW (Nat.le_trans ha (Nat.le_add_right _ _)) hx with ht|ht
  · rw [ht] at hm
    contradiction
  · exact ht he

theorem event_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/denominator W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  dictionary hW ha (cover s hW ha n)

end LangtonsAnt.BlackCountBound.Sluice
