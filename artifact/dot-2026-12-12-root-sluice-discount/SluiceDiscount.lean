import SluiceClosed

/-!
# Closed positive-width denominators, including W=1

The number of omitted keys is L(W)+1−D(W). Net savings are one
less, since a final/event slot is needed. At W=1 the one omitted
key cancels this slot, leaving the exact value D(1)=L(1)=2.
-/

namespace LangtonsAnt.BlackCountBound.Sluice

def rounded (W : Nat) := if W=1 then 2 else simple W

variable {W a : Nat}

theorem omitted (hW : 0<W) :
    Lexicon.count W+1-denominator W=(half W true).length ∧
    Lexicon.count (W+1)=Lexicon.count W+2*(Lexicon.count W+1-denominator W) := by
  have h := slots W
  have hh := growth hW
  omega

theorem savings (hW : 2≤W) :
    saved W-1 ≤ Lexicon.count W-denominator W ∧
    Lexicon.count W-denominator W=(half W true).length-1 ∧
    0<Lexicon.count W-denominator W := by
  have h := exact_saving hW
  have hl := lower hW
  have hn := slots W
  omega

theorem exact_discount (hW : 0<W) : denominator W<Lexicon.count W ↔ 2≤W := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    have he : W=1 := by omega
    rw [he,one.2,one.1] at h
    omega
  · exact proper

theorem rounded_one : rounded 1=2 := rfl

theorem bounds (hW : 0<W) :
    0<denominator W ∧ denominator W≤rounded W ∧ rounded W≤ceiling W := by
  refine ⟨positive W,?_⟩
  unfold rounded
  split
  · next h =>
    subst W
    have := upper 1
    have hh := one
    omega
  · have ht := simple_saving (W:=W) (by omega)
    exact ⟨ht.1,Nat.le_of_lt ht.2.2⟩

theorem rounded_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/rounded W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  Int.le_trans (Int.ofNat_le.mpr (Nat.div_le_div_left (bounds hW).2.1 (positive W)))
    (event_bound s hW ha n)

end LangtonsAnt.BlackCountBound.Sluice
