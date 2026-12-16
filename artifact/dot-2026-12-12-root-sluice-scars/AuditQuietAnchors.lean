import QuietAnchors

namespace LangtonsAnt.BlackCountBound.Sluice.Scars

example (a W K : Nat) (hW : 0<W) (ha : a≤W) :
    a+Start.peak W a-W≤K ↔
    ∀ f : FiniteState, Pigment.Ledger.Covered f a → ∃ j≤K, Exposed f.toState j W :=
  budget hW ha

example (a : Nat) :
    (∃ B, ∀ W, Start.peak W a≤W+B) ↔
      ∀ x∈Pigment.Prism.tree a, ∃ j, Scar (Pigment.Ledger.model x).toState j :=
  canonical a

example : (∀ a, ∃ B T, ∀ W≥T, Start.peak W a=W+B) ↔
    ∀ s : State, FiniteSupport s.board → ∃ j, Scar s j :=
  stabilization

example : (∀ a, ∃ B, ∀ W, Start.peak W a≤W+B) ↔ ∀ s : State,
    FiniteSupport s.board → ∃ p T, ∀ n≥T, (run s n).board p=true :=
  criterion

example (s : State) (hs : FiniteSupport s.board) (h : Law) (A K : Nat) :
    Stock s A K :=
  supply.mp h s hs A K

example (h : Law) (f : FiniteState) (K : Nat) :
    ∃ T, ∀ n≥T, K≤(f.run n).black.length :=
  finite_black h f K

example (h : ¬Law) :
    ∃ a, ∃ x∈Pigment.Prism.tree a, Pale (Pigment.Ledger.model x).toState ∧
      ∀ b≥a, ¬Bounded b ∧ Long (Pigment.Ledger.model x).toState b :=
  alternative.mp h

#print axioms floor
#print axioms balance
#print axioms base
#print axioms quiet
#print axioms model_bound
#print axioms budget
#print axioms worst
#print axioms late
#print axioms early
#print axioms mono
#print axioms slope
#print axioms step
#print axioms horizon
#print axioms ceiling
#print axioms attained
#print axioms stable
#print axioms all_widths
#print axioms retained
#print axioms uniform
#print axioms missed
#print axioms permanent
#print axioms cap
#print axioms dictionary
#print axioms canonical
#print axioms bounded
#print axioms eventual
#print axioms survives
#print axioms excess
#print axioms divergent
#print axioms failure
#print axioms active
#print axioms matched
#print axioms global
#print axioms stabilization
#print axioms cofinal
#print axioms shift
#print axioms frequent
#print axioms inventory
#print axioms stock
#print axioms supply
#print axioms grows
#print axioms black
#print axioms finite_black
#print axioms obstruction
#print axioms absent
#print axioms last
#print axioms visited
#print axioms classify
#print axioms covered
#print axioms criterion
#print axioms fixed
#print axioms pale
#print axioms alternative

end LangtonsAnt.BlackCountBound.Sluice.Scars
