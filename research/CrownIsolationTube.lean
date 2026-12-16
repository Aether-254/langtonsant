import CrownCertified
import CrownIsolation
import LinearWordTube

namespace LangtonsAnt.Oblique

variable {a b W T : Nat} {B : Int} {s : State}

theorem Tube.isolation_costs (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : CrownIsolation.Costs a b W :=
  ⟨h.wall_cost ha hb hn hf, h.gap_price ha hb hn hf,
    fun hab => h.crown_price ha hab hf, fun hba => h.first_exit_price hb hba hf⟩

theorem Tube.crown_rays (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (cap : 7*W ≤ 102*min a b) :
    5*a = 4*b ∨ 8*a = 9*b ∨
    (∃ m, a = 17*m ∧ b = 15*m ∧ 218*m ≤ W) ∨
    (∃ m, a = 7*m ∧ b = 9*m ∧ W = 102*m) ∨
    (∃ m, a = 8*m ∧ b = 7*m ∧ W = 102*m) :=
  CrownIsolation.isolate hn (h.isolation_costs ha hb hn hf) cap

theorem Tube.away_from_crown (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (h45 : 5*a ≠ 4*b) (h98 : 8*a ≠ 9*b) :
    218*min a b ≤ 15*W ∧
    (15*W = 218*min a b → ∃ m, a = 17*m ∧ b = 15*m ∧ W = 218*m) :=
  CrownIsolation.next_floor hn (h.isolation_costs ha hb hn hf) h45 h98

theorem consistent_away_from_crown {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W)
    (h45 : 5*a ≠ 4*b) (h98 : 8*a ≠ 9*b) :
    218*min a b ≤ 15*W :=
  ((tube_of_linear_word hc hv hs).away_from_crown ha hb hn
    (wordRealization_finite P w) h45 h98).1

#print axioms Tube.crown_rays
#print axioms Tube.away_from_crown
#print axioms consistent_away_from_crown

end LangtonsAnt.Oblique
