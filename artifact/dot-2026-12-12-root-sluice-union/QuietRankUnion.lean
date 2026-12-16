import QuietUnionOrigin

/-!
# Sharp gap for the uncorrected rank-union rule

At times 0 and 5 the blank seed has no endpoint difference
at the origin. The first query there is canceled by the fifth.
No union over the two selected sets can represent that site
at snapshot 1. This is a limitation of the rule, not an
information-theoretic impossibility for other decoders.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open XorArea (support)
noncomputable section

def ExactThrough (d : Nat) :=
  ∀ (s : State) (a z i : Nat), a≤i → i≤z → z≤a+d →
    envelope s (book s [a,z]) i=(support s i).length

theorem missed :
    HueArea.count blank (pool (book blank [0,5])) 1=0 ∧
      (support blank 1).length=1 := by decide

theorem counterexample :
    envelope blank (book blank [0,5]) 1=0 ∧ (support blank 1).length=1 := by
  have := pointwise (valid_book blank [0,5]) 1
  rw [missed.1] at this
  exact ⟨by omega,missed.2⟩

theorem sharp (d : Nat) : ExactThrough d ↔ d≤4 := by
  constructor
  · intro h
    by_cases hw : d≤4
    · exact hw
    have he := h blank 0 5 1 (by decide) (by decide) (by omega)
    rw [counterexample.1,counterexample.2] at he
    contradiction
  intro hd s a z i ha hz hg
  exact reconstruct s (by simp : a∈[a,z]) (by simp : z∈[a,z]) ha hz (by omega)

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
