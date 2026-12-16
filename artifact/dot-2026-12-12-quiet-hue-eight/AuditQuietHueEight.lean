import QuietHueEight

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight

open RankUnion (origin)
open HueDecode (counts)
open RangePower.Root.Phase (Hue)
open XorArea (support)

example (s : State) {a z i : Nat} (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    read (origin s) (counts s a) (counts s z) a z i (flags s a)=counts s i :=
  decoding s ha hz hg

example (s : State) {a z i : Nat} (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    decode (origin s) (counts s a) (counts s z) a z (encode s a z) i=
      (support s i).length :=
  exact_code s ha hz hg

example (C : Hue) : Variation C := individual C

example : ¬Capacity 6 14 8 := fun h => (by have := lower_eight h; omega)

example (L b : Nat) (hl : L≤8) :
    (∀ a, Capacity a (a+L) (2^b)) ↔ L-4≤b :=
  minimum hl

example : decode clock0 base base 6 14 0 10=10 := by decide
example : decode clock0 base base 6 14 15 10=2 := by decide

#print axioms index
#print axioms first_color
#print axioms first_channel
#print axioms queries
#print axioms clear_after
#print axioms clear_tail
#print axioms repeat_count
#print axioms start_bit
#print axioms mixed
#print axioms correct_hue
#print axioms decoding
#print axioms correct
#print axioms mark
#print axioms asked
#print axioms needed
#print axioms first_use
#print axioms agreement
#print axioms agree
#print axioms local_flip
#print axioms flip
#print axioms unique
#print axioms unchanged
#print axioms detect
#print axioms infer
#print axioms equivalent
#print axioms limit
#print axioms extract
#print axioms recovers
#print axioms exact_code
#print axioms upper
#print axioms vector_inj
#print axioms lower
#print axioms Case.gives
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms at11_4
#print axioms at11_8
#print axioms at12_2
#print axioms at12_4
#print axioms at12_8
#print axioms at13_1
#print axioms at13_2
#print axioms at13_4
#print axioms at13_6
#print axioms at13_8
#print axioms retrieve
#print axioms Case.bits
#print axioms all_asked
#print axioms varies
#print axioms individual
#print axioms lower_five
#print axioms lower_six
#print axioms lower_seven
#print axioms lower_eight
#print axioms Capacity.mono
#print axioms sufficient
#print axioms necessary
#print axioms sharp_at_six
#print axioms minimum

end LangtonsAnt.BlackCountBound.Sluice.HueEight
