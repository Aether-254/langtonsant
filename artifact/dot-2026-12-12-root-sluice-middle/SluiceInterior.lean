import SluiceWindows

/-!
# Two-ended pruning: use the middle of each quiet pair

An interior W-key is neither a Sluice terminal hole nor the
reverse-complement of a terminal hole. The observation offset
is k=1 for r=2 transitions, so both uncatalogued endpoints
are paid. The number of additional omissions is the size of
the source-only set, not the total number of sources.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Lexicon (mark)

def interior (W : Nat) := (kept W).filter (fun x => !decide (reverseBits x∈holes W))
def margin (W : Nat) := (kept W).filter (fun x => decide (reverseBits x∈holes W))
def cost (W : Nat) := fee (interior W) 2

variable {s : State} {W a n : Nat} {x : List Bool}

theorem interior_iff : x∈interior W ↔ x∈kept W ∧ reverseBits x∉holes W := by
  simp [interior]

theorem margin_iff : x∈margin W ↔ x∈kept W ∧ reverseBits x∈holes W := by
  simp [margin]

theorem paid (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    Covers s W a n 2 1 (interior W) := by
  intro i _ h
  have h₀ := Lexicon.empty h (Nat.zero_lt_succ 1)
  rw [Nat.add_zero] at h₀
  have h₁ := Lexicon.empty h (Nat.lt_succ_self 1)
  refine interior_iff.mpr ⟨keep_iff.mpr ⟨Lexicon.physical _ _ _,?_⟩,?_⟩
  · intro hx
    rcases triggers hW (by omega : W≤a+i+1) hx with ht|ht
    · rw [h₁.1] at ht;contradiction
    · exact ht h₁.2
  · intro hx
    rcases before hW (by omega : W≤a+i) hx with ht|ht
    · rw [h₀.1] at ht;contradiction
    · exact ht h₀.2

theorem cost_positive (W : Nat) : 2≤cost W := Nat.le_add_left _ _

theorem cost_exact (W : Nat) :
    cost W+(margin W).length=denominator W+1 := by
  have ht := (List.filter_append_perm (fun x => decide (reverseBits x∈holes W))
    (kept W)).length_eq
  rw [List.length_append] at ht
  change (margin W).length+(interior W).length=(kept W).length at ht
  unfold cost fee denominator
  omega

theorem net (W : Nat) : cost W<denominator W ↔ 2≤(margin W).length := by
  have := cost_exact W
  omega

theorem tally (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    n+1≤(mark s W a n+1)*cost W := by
  have ht := dictionary hW ha (by decide) (paid s hW ha n)
  rw [←Lexicon.events] at ht
  have hn : n/cost W≤mark s W a n := Int.ofNat_le.mp ht
  have hp := cost_positive W
  exact (Nat.div_lt_iff_lt_mul (by omega : 0<cost W)).mp (Nat.lt_succ_of_le hn)

theorem event_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/cost W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  dictionary hW ha (by decide) (paid s hW ha n)

theorem deadline (hW : 0<W) (ha : W≤a)
    (he : missCount s W a n+evictionCount s W a n=0) :
    n≤(interior W).length+1 := by
  rw [←Lexicon.events] at he
  exact Nat.le_of_lt_succ (short hW ha (by decide) (paid s hW ha n) (by omega))

theorem trivial (n W : Nat) (hn : n≤1) : n/cost W=0 := by
  have := cost_positive W
  exact Nat.div_eq_of_lt (by omega)

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
