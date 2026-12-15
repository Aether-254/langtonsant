import BookChart

/-!
# Online discovery test

Track k discovered sites, c of them initially black. The chosen
normalization forces the first read to be white but may swap the
two colors. Therefore we use the less frequent color as a lower
bound on the original black budget. Before each fresh query, check
the elapsed time for the complete prefix with k discovered sites.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

def lit (t : Tape) := t.known.testBit (Tape.pair t.x t.y)
def shade (t : Tape) := t.black.testBit (Tape.pair t.x t.y)

def fee (k c : Nat) := chart k (min c (k-c))

def scan : Nat → Nat → Nat → Tape → Bool
  | 0,k,c,t => !lit t && decide (k=18 ∧ 55≤fee k c)
  | r+1,k,c,t =>
    if lit t then scan r k c (t.advance (shade t))
    else decide (55-(r+1)≤fee k c) && (decide (k=18) ||
      (scan r (k+1) c (t.advance false) && scan r (k+1) (c+1) (t.advance true)))

def Verified := scan 55 1 0 Profile.white=true

end LangtonsAnt.RangePower.Root.TraceBook
