import HairpinRoute

/-!
# Excluding bridges shorter than three edges

Only two lists of twenty-two possible onset phases and seven short
words are checked. Numerical tests give necessary conditions here.
They are not used as positive certificates for the surviving entries.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

def exceptions : List (Nat × Nat) :=
  [(7,49),(7,67),(49,7),(49,97),(67,7),(67,97),(97,49),(97,67)]

def Accepted (g k : Nat) (w : List Bool) :=
  Matches (104-g) (104-k) (roll w) →
      w=[true,false] ∧ (104-g,104-k) ∈ exceptions

instance (g k : Nat) (w : List Bool) : Decidable (Accepted g k w) := by
  unfold Accepted;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem screen : ∀ g ∈ delays, ∀ k ∈ delays, ∀ w ∈ words,
    Accepted g k w := by
  decide +kernel

variable {s : State} {n : Nat}

theorem short_bridges (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) (hn : n≤2) :
    n=2 ∧ ∃ i j B, (i,j) ∈ exceptions ∧ Chart s n i j B ∧
      Course B (roll [true,false]) (run (post B) n) := by
  obtain ⟨g,hg,k,hk,B,w,hw,he,hc,hr,hm⟩ := test h lo hn
  obtain ⟨rfl,ht⟩ := screen g hg k hk w hw hm
  exact ⟨he.symm,_,_,B,ht,hc,hr⟩

end LangtonsAnt.Bilateral.Hairpin
