import RelayFinite

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)

example {m a b K : Nat} (hv : Valid m a b K) (hb : 0<b) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ A∈grow O (cutoff b K) m, Deficit A t a b :=
  shapes_iff hv hb

example {A P Q : List Point} {m a b K n : Nat} {s : State}
    (hv : Valid m a b K) (hb : 0<b) (ha : Part A P Q)
    (hp : P.length≤m) (hq : Q.length≤m) (hn : b*n≤a*inside A s n) :
    gain b K*n ≤ toll m a b K*(both A P Q (stepSize b K) s n+1) :=
  both_freq hv hb ha hp hq hn

#print axioms Part.symm
#print axioms arrow_shift
#print axioms fast_shift
#print axioms freq_cut
#print axioms freq_tail
#print axioms Arrow.pay
#print axioms freq_pos
#print axioms first
#print axioms last
#print axioms Ordered.pre
#print axioms switch
#print axioms Arrow.nohit
#print axioms Ordered.cleave
#print axioms only
#print axioms Ordered.sum
#print axioms Ordered.bound
#print axioms Arrow.slow
#print axioms directed
#print axioms Solid.pre
#print axioms Solid.bound
#print axioms pivot
#print axioms undirected
#print axioms gain_pos
#print axioms compare
#print axioms side
#print axioms directed_freq
#print axioms both_freq
#print axioms contact
#print axioms cross
#print axioms Near.symm
#print axioms Near.box
#print axioms move_near
#print axioms arrow_near
#print axioms cutoff_le
#print axioms excess
#print axioms prominent
#print axioms Growth.seed
#print axioms Growth.nodup
#print axioms Growth.count_le
#print axioms Growth.length_le
#print axioms Network.full
#print axioms Network.expand
#print axioms Network.extend
#print axioms Network.order
#print axioms Growth.stay
#print axioms Growth.network
#print axioms Near.taxi
#print axioms Growth.spans
#print axioms Network.spans
#print axioms same
#print axioms reorder
#print axioms growth_iff
#print axioms growth_echo_iff
#print axioms growth_mild_iff
#print axioms obstruction
#print axioms stencil_iff
#print axioms grow_iff
#print axioms shapes_iff

end LangtonsAnt.RangePower.Root.Adaptive.Relay
