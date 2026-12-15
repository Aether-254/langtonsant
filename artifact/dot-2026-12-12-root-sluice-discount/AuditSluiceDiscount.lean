import SluiceDiscount

namespace LangtonsAnt.BlackCountBound.Sluice

example : Lexicon.count 1 = 2 ∧ denominator 1 = 2 ∧ rounded 1=2 :=
  ⟨one.1,one.2,rounded_one⟩

example (W : Nat) (hW : 2≤W) : denominator W < Lexicon.count W :=
  proper hW

example (W : Nat) (hW : 2≤W) :
    61*1501^W ≤ 80*1000^W*(Lexicon.count W+1-denominator W) := by
  rw [(omitted (W:=W) (by omega)).1]
  exact Bridge.growing hW

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    ((n/rounded W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  rounded_bound s hW ha n

#print axioms Bridge.restore
#print axioms Bridge.carrier
#print axioms Bridge.cards
#print axioms Bridge.west
#print axioms Bridge.collar
#print axioms Bridge.even
#print axioms Bridge.gate_unique
#print axioms Bridge.unique
#print axioms Bridge.toll
#print axioms Bridge.odd
#print axioms Bridge.one
#print axioms Bridge.binary
#print axioms Bridge.power
#print axioms Bridge.rate
#print axioms Bridge.more
#print axioms Bridge.growing
#print axioms slots
#print axioms one
#print axioms ceil_le
#print axioms estimate
#print axioms lower
#print axioms upper
#print axioms proper
#print axioms exact_saving
#print axioms simple_saving
#print axioms improved
#print axioms simple_bound
#print axioms omitted
#print axioms savings
#print axioms exact_discount
#print axioms rounded_one
#print axioms bounds
#print axioms rounded_bound

end LangtonsAnt.BlackCountBound.Sluice
