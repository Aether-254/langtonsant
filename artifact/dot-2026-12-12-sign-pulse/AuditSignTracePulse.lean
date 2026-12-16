import SignTracePulse

namespace LangtonsAnt.SignTrace.Pulse

example : Delta.EndAt blank 9977 (9977+206) := blank_edge 9977 (by decide)

example : Delta.EndAt blank 10032 10185 := blank_edge 10032 (by decide)

example : Delta.EndAt blank 10033 10285 := blank_edge 10033 (by decide)

example {s : State} {U t p : Nat} {v w : Point} (hs : StandardHighwayFrom s U v)
    (h : HighwayFrom s t p w) (hp : 0<p) :
    ∃ D, Delta.EndAt s t D ∧ 153≤D-t ∧ D-t≤252 ∧ D-t≠172 := by
  refine ⟨_,rewind hs h hp,?_⟩
  rw [Nat.add_sub_cancel_left]
  exact range_lag _

#print axioms site
#print axioms far
#print axioms walk_sound
#print axioms cover_sound
#print axioms checked
#print axioms chart
#print axioms barrier
#print axioms ink
#print axioms guide_end
#print axioms coupled
#print axioms aligned
#print axioms fixed
#print axioms transfer
#print axioms shifted
#print axioms block
#print axioms time
#print axioms at_shift
#print axioms periodic
#print axioms jump_mod
#print axioms chart_jump
#print axioms formula
#print axioms histogram
#print axioms edges
#print axioms range_lag
#print axioms measured
#print axioms shift_ink
#print axioms previous
#print axioms rewind
#print axioms entire
#print axioms attained
#print axioms spectrum
#print axioms minimum
#print axioms exact_period
#print axioms edge_at
#print axioms blank_edge

end LangtonsAnt.SignTrace.Pulse
