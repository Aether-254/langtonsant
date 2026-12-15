import LagCensus

/-!
# Two kinds of shortening

Global languages are monotone by taking a prefix of each longer
word. For a fixed measured interval the appropriate operation is
instead to drop the oldest letters of each read suffix, keeping
its right endpoint fixed. Both operations weakly reduce the
number of different words needed.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open Lexicon (count seen Covers)
open Pigment.Ledger (tape)

variable {s : State} {V W a n t : Nat} {D : List (List Bool)}

theorem tape_length (s : State) (k : Nat) : (tape s k).length=k := by
  simp only [tape,List.length_map,List.length_range]

theorem monotone (h : V≤W) : count V≤count W := by
  have hs : Pigment.Prism.tree V ⊆
      (Pigment.Prism.tree W).map (fun w => w.take V) := by
    intro w hw
    obtain ⟨t,rfl⟩ := Pigment.Prism.tree_iff.mp hw
    apply List.mem_map.mpr
    refine ⟨tape t W,Pigment.Prism.tree_iff.mpr ⟨t,rfl⟩,?_⟩
    conv => lhs;arg 2;rw [←Nat.add_sub_of_le h,Pigment.Gloss.split_tape]
    have he (A B : List Bool) (hl : A.length=V) : (A++B).take V=A := by
      rw [←hl];simp
    exact he _ _ (tape_length _ _)
  have ht := (Pigment.Prism.unique _).length_le_of_subset hs
  rwa [List.length_map] at ht

theorem ending (s : State) (h : V≤W) (ht : W≤t) :
    (readSuffix s W t).drop (W-V)=readSuffix s V t := by
  rw [←Lexicon.repr,←Lexicon.repr]
  have hu : tape (run s (t-W)) W =
      tape (run s (t-W)) (W-V) ++ tape (run s (t-V)) V := by
    have he := Pigment.Gloss.split_tape (run s (t-W)) (W-V) V
    rwa [Nat.sub_add_cancel h,←run_add,show t-W+(W-V)=t-V by omega] at he
  rw [hu]
  have he (A B : List Bool) (hl : A.length=W-V) : (A++B).drop (W-V)=B := by
    rw [←hl];simp
  exact he _ _ (tape_length _ _)

theorem shorten (h : V≤W) (ha : W≤a) (hd : Covers s W a n D) :
    Covers s V a n (D.map (fun w => w.drop (W-V))) :=
  fun i hi => List.mem_map.mpr ⟨_,hd i hi,ending s h (by omega)⟩

theorem fewer (s : State) (h : V≤W) (ha : W≤a) (n : Nat) :
    (seen s V a n).length≤(seen s W a n).length := by
  have ht := Lexicon.least (shorten h ha (Lexicon.observed s W a n))
  rwa [List.length_map] at ht

theorem full_gain (s : State) (W n : Nat) :
    n/count W ≤ n/count (round W) :=
  Nat.div_le_div_left (monotone (Nat.sub_le W (W%4))) (Lexicon.positive s _)

theorem local_gain (s : State) (ha : W≤a) (n : Nat) :
    n/(seen s W a n).length ≤ n/(seen s (round W) a n).length :=
  Nat.div_le_div_left (fewer s (Nat.sub_le W (W%4)) ha n)
    (Lexicon.sizes s (round W) a n).1

end LangtonsAnt.BlackCountBound.Lag
