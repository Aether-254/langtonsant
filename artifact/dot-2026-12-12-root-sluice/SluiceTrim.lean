import SluiceHole

/-!
# Size of the trimmed read dictionary

If L(W) is the number of all legal W-read rows, then exactly
(L(W+1)−L(W))/2 distinct keys are deleted for W positive. The
event denominator includes one extra slot per stamp for the
terminal snapshot or the transition carrying that stamp's event.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open Pigment.Prism (tree)
open Lexicon (count)

def kept (W : Nat) := (tree W).filter (fun w => !decide (w∈holes W))
def denominator (W : Nat) := (kept W).length+1

variable {W : Nat} {x : List Bool}

theorem keep_iff : x∈kept W ↔ x∈tree W ∧ x∉holes W := by
  simp [kept]

theorem deleted (W : Nat) :
    ((tree W).filter (fun w => decide (w∈holes W))).length=(holes W).length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset ((Pigment.Prism.unique W).filter _)
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · apply (distinct W).length_le_of_subset
    intro y hy
    exact List.mem_filter.mpr ⟨holes_subset W hy,decide_eq_true hy⟩

theorem ledger_size (W : Nat) :
    (kept W).length + (half W true).length = count W := by
  have ht := (List.filter_append_perm (fun w => decide (w∈holes W)) (tree W)).length_eq
  rw [List.length_append,deleted,holes,List.length_map,Nat.add_comm] at ht
  exact ht

theorem size (hW : 0<W) :
    2*denominator W + count (W+1) = 3*count W + 2 := by
  have := ledger_size W
  rw [denominator,growth hW]
  omega

theorem discount (hW : 0<W) :
    denominator W < count W ↔ count W+2 < count (W+1) := by
  have := size hW
  omega

theorem positive (W : Nat) : 0<denominator W :=
  Nat.succ_pos _

end LangtonsAnt.BlackCountBound.Sluice
