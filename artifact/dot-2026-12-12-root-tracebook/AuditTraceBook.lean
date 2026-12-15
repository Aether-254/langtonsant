import TraceBook

namespace LangtonsAnt.RangePower.Root.TraceBook

example (s : State) (T : Nat) :
    19 ≤ Mouth.Pocket.Ten.rangeSize (run s T) 60 :=
  min_nineteen s T (by decide)

example (M : Nat) :
    (∃ t, InkAtMost t M ∧ Mouth.Pocket.Ten.rangeSize t 55≤18) ↔ 7≤M :=
  threshold (m:=18) (M:=M) (Nat.le_refl 18)

example : Adaptive.Valid 11 48 41 189 :=
  (occupancy (by decide) (by decide)).mpr (by decide)
example : ¬ Adaptive.Valid 11 48 41 188 := by
  rw [occupancy (by decide) (by decide)]
  decide
example : Adaptive.Valid 9 16 13 62 :=
  (occupancy (by decide) (by decide)).mpr (by decide)
example : ¬ Adaptive.Valid 9 16 13 61 := by
  rw [occupancy (by decide) (by decide)]
  decide

#print axioms chart_table
#print axioms cap_table
#print axioms clipped
#print axioms rows
#print axioms cols
#print axioms chart_mono
#print axioms bounded
#print axioms ink_threshold
#print axioms lit_iff
#print axioms shade_eq
#print axioms Charged.boot
#print axioms Charged.bound
#print axioms Known.next
#print axioms now
#print axioms Charged.keep
#print axioms Charged.new
#print axioms Saved.boot
#print axioms Saved.next
#print axioms Saved.old
#print axioms Saved.fresh
#print axioms Saved.bound
#print axioms payment
#print axioms tail
#print axioms below
#print axioms sound
#print axioms white
#print axioms shift
#print axioms swap
#print axioms Sparse.shift
#print axioms Sparse.swap
#print axioms anchored
#print axioms upper
#print axioms unrestricted
#print axioms range
#print axioms cost
#print axioms Row.forced
#print axioms Row.both
#print axioms collect_spec
#print axioms test_sound
#print axioms InkAtMost.finite
#print axioms lower
#print axioms upper_ink
#print axioms exact_of
#print axioms free_of
#print axioms ink_of
#print axioms local_ink
#print axioms bits_of
#print axioms strict
#print axioms full
#print axioms attain
#print axioms plateau_of
#print axioms price_iff
#print axioms shelf_bounds
#print axioms hinge_small
#print axioms staircase
#print axioms scale
#print axioms short_fee
#print axioms augment
#print axioms local_debt
#print axioms total_debt
#print axioms block_fee
#print axioms pay
#print axioms misses_eq
#print axioms second
#print axioms necessary
#print axioms exchange
#print axioms exact_line
#print axioms exact_debt
#print axioms exact_small
#print axioms line
#print axioms odd_peel
#print axioms even_peel
#print axioms gain_lt
#print axioms strict_inside
#print axioms strict_outside
#print axioms corners
#print axioms exact_ink
#print axioms exact_free
#print axioms canonical
#print axioms threshold
#print axioms window
#print axioms both_colors
#print axioms min_nineteen
#print axioms plateau
#print axioms sixty
#print axioms occupancy
#print axioms exterior
#print axioms exterior_finite
#print axioms at_eleven
#print axioms at_seventeen
#print axioms at_eighteen
#print axioms part0
#print axioms part1
#print axioms part2
#print axioms part3
#print axioms part4
#print axioms part5
#print axioms part6
#print axioms part7
#print axioms checked
#print axioms realized
#print axioms trials
#print axioms nineteen

end LangtonsAnt.RangePower.Root.TraceBook
