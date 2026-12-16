import SignTraceDual

namespace LangtonsAnt.SignTrace.Pulse.Decode

example : Consecutive 3 := (window 3).mpr (by decide)

example : ¬Consecutive 2 := fun h => (by decide : ¬3≤2) ((window 2).mp h)

example (n : Nat) : recover 2 (lag n) (lag (n+2)) 0=some (n%104) := skip n

example : ¬Resolves blank 10000 1 1 :=
  fun h => (by decide : ¬¬Bad (1%104)) ((unassisted Oblique.Clock.first_standard 1).mp h)

example : Resolves blank 10000 19 3 ∧ ¬Resolves blank 10000 19 2 := by
  rw [symbols Oblique.Clock.first_standard,symbols Oblique.Clock.first_standard]
  decide

#print axioms mod_lag
#print axioms side
#print axioms adjacent
#print axioms monotone
#print axioms collision
#print axioms interval
#print axioms obstruct
#print axioms blocked
#print axioms dual
#print axioms pair_mod
#print axioms adjacent_pair
#print axioms clash
#print axioms spacing
#print axioms minimum_spacing
#print axioms between_flat
#print axioms narrow
#print axioms triple_of_gap
#print axioms triple_clash
#print axioms widths
#print axioms cap_pos
#print axioms diameter
#print axioms distinguished
#print axioms upper
#print axioms lower
#print axioms alphabet
#print axioms binary
#print axioms correct
#print axioms invalid
#print axioms actual
#print axioms no_tag
#print axioms plain
#print axioms skip
#print axioms window
#print axioms shifted_phase
#print axioms sample
#print axioms raw
#print axioms observe
#print axioms blank_samples
#print axioms pair
#print axioms realizes
#print axioms experiment
#print axioms symbols
#print axioms fixed_width
#print axioms unassisted

end LangtonsAnt.SignTrace.Pulse.Decode
