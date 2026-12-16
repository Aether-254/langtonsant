import QuietRankUnion

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion

open RangePower.Root.Phase (Hue)
open XorArea (support)
open Tubes (area)

example {s : State} {E : List View} {C : Hue} {j i : Nat} (h : Valid s E)
    (hm : mask s E C j i=1) :
    j≤HueArea.count s (RangePower.Root.Phase.part C (pool E)) i :=
  (rank h hm).2.2

example {s : State} {E F : List View} (hE : Valid s E) (hF : Valid s F) (C : Hue) (i : Nat) :
    load s (E++F) C i=max (load s E C i) (load s F C i) :=
  merge hE hF C i

example {s : State} {E : List View} (h : Valid s E) (a z : Nat) :
    bill s E a z≤area (HueArea.count s (pool E)) a z :=
  window h a z

example {s t : State} {E : List View} (h : origin s=origin t)
    (hp : ∀ e∈E, (run s e.time).pos=(run t e.time).pos) :
    envelope s E=envelope t E :=
  determined h hp

example (s : State) (a : Nat) :
    envelope s (book s [a,a+4]) (a+2)=(support s (a+2)).length :=
  reconstruct s (by simp : a∈[a,a+4]) (by simp : a+4∈[a,a+4])
    (by omega) (by omega) (by omega)

example : ExactThrough 4 ∧ ¬ExactThrough 5 :=
  ⟨(sharp 4).mpr (by decide),fun h => (by have := (sharp 5).mp h;omega)⟩

#print axioms cons
#print axioms append
#print axioms single
#print axioms member
#print axioms nodup
#print axioms inside
#print axioms fits
#print axioms bit_one
#print axioms unit_bit
#print axioms binary
#print axioms mask_one
#print axioms stamped
#print axioms rank
#print axioms at_most
#print axioms prefix_cap
#print axioms grouped
#print axioms pointwise
#print axioms full
#print axioms lower_bit
#print axioms lower
#print axioms units
#print axioms full_stack
#print axioms extends_to
#print axioms stack
#print axioms ext
#print axioms merge
#print axioms cap_one
#print axioms singleton
#print axioms alone
#print axioms contains
#print axioms monotone
#print axioms covers
#print axioms maximum
#print axioms repeated
#print axioms offset
#print axioms measure
#print axioms integrate
#print axioms window
#print axioms unrestricted
#print axioms double_count
#print axioms inclusion
#print axioms piece_balance
#print axioms cap
#print axioms piece_lip
#print axioms lower_piece
#print axioms load_lip
#print axioms frozen
#print axioms lip
#print axioms bounded
#print axioms center
#print axioms observed
#print axioms stays
#print axioms static
#print axioms steady
#print axioms bracket
#print axioms interpolate
#print axioms exact_at
#print axioms exact_window
#print axioms genuine
#print axioms valid_book
#print axioms complete
#print axioms reconstruct
#print axioms collected
#print axioms next
#print axioms clock
#print axioms bit_data
#print axioms mask_data
#print axioms determined
#print axioms missed
#print axioms counterexample
#print axioms sharp

end LangtonsAnt.BlackCountBound.Sluice.RankUnion
