import QuietHueEnergy

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea

example (f : Nat → Nat) (t L k : Nat) (hs : Slow f) (hl : 0<L) (hp : Plateau f t L k) :
    4*(k-1)≤t ∧ k*(L+4*(k-1))≤Tubes.area f (t-4*(k-1)+1) (t+L+4*(k-1)+1) :=
  full hs hl hp

example (s : State) (b : Bool) (n D : Nat) (xs : List Point)
    (h : Patch s b n D xs) (hd : 0<D) :
    4*xs.length+2*D≤n+5 ∧
      4*xs.length*(D+xs.length-1)≤Tubes.area (count s xs)
        (n-(2*D+4*(xs.length-1))) (n+2*D+4*(xs.length-1)+2) :=
  depth_bound h hd

example (s : State) (n : Nat) (xs : List Point) (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    xs.length*xs.length ≤ 4*energy xs ∧
      4*energy xs≤Tubes.area (count s xs) (n+1-4*xs.length) (n+4*xs.length) :=
  footprint hd hb

example (s : State) (n R : Nat) (xs : List Point) (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hr : ∀ C, 4*(RangePower.Root.Phase.part C xs).length≤R) :
    4*energy xs≤Tubes.area (count s xs) (n+1-R) (n+R) :=
  energy_bound hd hb hr

#print axioms widen
#print axioms gain
#print axioms layers
#print axioms full
#print axioms member
#print axioms contact
#print axioms phase
#print axioms identity
#print axioms changed
#print axioms at_most_one
#print axioms slow
#print axioms frame
#print axioms untouched
#print axioms level
#print axioms plateau
#print axioms exact_frame
#print axioms estimate
#print axioms depth_bound
#print axioms quartet
#print axioms square
#print axioms same
#print axioms decompose
#print axioms partition
#print axioms component
#print axioms energy_bound
#print axioms double
#print axioms quad
#print axioms scalar
#print axioms footprint

end LangtonsAnt.BlackCountBound.Sluice.HueArea
