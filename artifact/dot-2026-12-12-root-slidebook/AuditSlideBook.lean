import SlideBook

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide

example (s : State) (h : Mouth.Pocket.Ten.rangeSize s 46≤16) :
    18≤Mouth.Pocket.Ten.rangeSize (run s 2) 46 := by
  rw [show 46=cap 16 by decide] at h ⊢
  exact two_shift (m:=16) (by decide) (by decide) (by decide) h

example (s : State) (T n : Nat) : 151*(n/8)+18*(n%8) ≤ load (run s T) 55 n :=
  repeat_blocks (L:=55) (r:=18) (H:=151) (g:=8) (cost checked (m:=17) (by decide) (by decide))
    (fourth checked (by decide) (by decide)) _ _

example (s : State) : 488≤load s 46 28 :=
  third checked (L:=46) (by decide) (by decide) s

#print axioms left
#print axioms right
#print axioms add_sizes
#print axioms full
#print axioms middle
#print axioms bounded
#print axioms submodular
#print axioms equal_span
#print axioms positive
#print axioms bond
#print axioms separated
#print axioms adjacent
#print axioms slots
#print axioms different
#print axioms low_mem
#print axioms quotient_nodup
#print axioms quota
#print axioms payment
#print axioms mean
#print axioms load_zero
#print axioms load_succ
#print axioms end_swap
#print axioms sweep
#print axioms interpolate
#print axioms load_floor
#print axioms chord
#print axioms across
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms load_add
#print axioms repeat_blocks
#print axioms step_record
#print axioms fresh_two
#print axioms jump_sum
#print axioms close_step
#print axioms jump
#print axioms four_windows
#print axioms local_cost
#print axioms budget
#print axioms eight
#print axioms restricted
#print axioms nearly
#print axioms sparse_starts
#print axioms rare
#print axioms load_eight
#print axioms eight_price
#print axioms squeeze
#print axioms two_new
#print axioms two_shift

end LangtonsAnt.RangePower.Root.TraceBook.Slide
