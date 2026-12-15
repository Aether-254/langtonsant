import RecentBook

namespace LangtonsAnt.RangePower.Root.TraceBook.Recent

example (s : State) (W T n : Nat) :
    (TraceBook.Ledger.colored (run s T) (history s W T) true n : Int) =
      BlackCountBound.missCount s W T n := dark _ _ _ _

example (s : State) (T n : Nat) : n≤56*(distant s 18 T n).length+55 :=
  eighteen _ _ _

example (s : State) (T : Nat) (h : Mouth.Pocket.Ten.rangeSize (run s T) 55≤18) :
    3≤BlackCountBound.missCount s 4 T 55 ∧ 3≤BlackCountBound.evictionCount s 4 T 55 :=
  four (by decide) h

#print axioms distant_mem
#print axioms capacity
#print axioms demand
#print axioms none_extra
#print axioms count
#print axioms positive
#print axioms bit
#print axioms dark
#print axioms black_eq
#print axioms white_eq
#print axioms both
#print axioms alternative
#print axioms interval
#print axioms cache_change
#print axioms begin_count
#print axioms end_count
#print axioms spill
#print axioms joint
#print axioms events
#print axioms long_gaps
#print axioms eighteen
#print axioms eleven
#print axioms endpoint_cost
#print axioms restricted
#print axioms four

end LangtonsAnt.RangePower.Root.TraceBook.Recent
