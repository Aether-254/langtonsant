import Stride

namespace LangtonsAnt.RangePower.Root.Stride

example (s : State) (T : Nat) (C : Phase.Hue) :
    4≤(Phase.part C (sites (run s T) 60)).length :=
  color_window (by decide : 0<3) (Nat.le_refl _) (Nat.le_refl _) s T C

example (C : Phase.Hue) :
    ∃ s, FiniteSupport s.board ∧ (Phase.part C (sites s 59)).length≤3 :=
  (exact_color (by decide : 0<3) (Nat.le_refl _) C).mpr (by decide)

example {A : List Point} (h : A.length=11) (s : State) :
    10≤Phase.outside A s 120 := by
  have ht := mixed (by omega : 8≤A.length) (by omega) s 120
  rw [h,show pairFee 120=4 by decide] at ht
  exact ht

#print axioms pin_eq
#print axioms Budget.bound
#print axioms Budget.put
#print axioms Pending.here
#print axioms Pending.next
#print axioms sound
#print axioms origin
#print axioms Covers.crop
#print axioms Covers.shift
#print axioms Covers.mirror
#print axioms Covers.white
#print axioms upper
#print axioms limit
#print axioms hits
#print axioms residue
#print axioms sample_phase
#print axioms phase_cost
#print axioms block_cost
#print axioms patch_charge
#print axioms pressure
#print axioms Row.both
#print axioms Row.forced
#print axioms play_covers
#print axioms line_size
#print axioms example_of
#print axioms exact_of
#print axioms offset_iff
#print axioms Marked.delay
#print axioms Marked.crop
#print axioms test_sound
#print axioms late_finite
#print axioms marked_upper
#print axioms marked_of
#print axioms loss
#print axioms losses_exact
#print axioms losses
#print axioms combined
#print axioms slope
#print axioms marked_sites
#print axioms Marked.cost
#print axioms budget_of
#print axioms every_of
#print axioms range_of
#print axioms fee_ge
#print axioms fee_late
#print axioms charge
#print axioms budget
#print axioms interpolate
#print axioms trial
#print axioms late_trial
#print axioms exact_stride
#print axioms exact_color
#print axioms color_window
#print axioms sixteen
#print axioms missing
#print axioms escape
#print axioms mixed
#print axioms exterior
#print axioms eleven
#print axioms checked

end LangtonsAnt.RangePower.Root.Stride
