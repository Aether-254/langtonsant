import BasinLaceReport
import BasinLaceTree556
import BasinLaceTree577
import BasinLaceTree677
import BasinOctCertified

/-! Shorter intermediate clean windows, with all launch tests discharged. -/
namespace LangtonsAnt.Basin.Lace
open Ripple.Fibre

theorem checked : Checked := ⟨T556.small,T556.closed,T577.closed,T677.closed⟩

theorem first : Rule 5 5 6 := checked.first
theorem second : Rule 7 7 7 := checked.second

variable {s : State} {P T N K C : Nat} {v : Point} {X : Int} {L : List Point}

theorem fresh (hs : s.pos.1<X) (hc : Clear s X) (hL : Covers s N L) :
    work ((run s N).pos.1-X).toNat ≤ amount L X ((run s N).pos.1-X).toNat :=
  checked.fresh Oct.checked hs hc hL

theorem cost (s : State) (N : Nat) :
    total (Spray.travel s N)≤volume s N+31*Wing.projected s N 0 N :=
  checked.travel Oct.checked s N

theorem endpoint (s : State) (N : Nat) :
    8*Spray.travel s N≤volume s N+31*Wing.projected s N 0 N+32 :=
  checked.displacement Oct.checked s N

theorem any_window (s : State) (i n : Nat) :
    8*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+31*Spray.initiallyBlack (run s i) n+32 :=
  checked.any_window Oct.checked s i n

theorem diameter (s : State) {i j : Nat} (hi : i≤N) (hj : j≤N) :
    8*Wing.apart s i j≤volume s N+31*Wing.projected s N i j+62 :=
  checked.diameter Oct.checked hi hj s

theorem limit (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (Spray.initiallyBlack s) P C) :
    8*peak v≤K+weight (peak v)*C :=
  checked.limit Oct.checked h hp hk hc

theorem exact_mask (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    8*peak v≤K+price (peak v) (Screen.mask s T P v) :=
  checked.exact_cost Oct.checked h hp hk

theorem by_runs (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    8*peak v≤K+6*Screen.q s T P v+25*Screen.f s T P v :=
  checked.layer Oct.checked h hp hk

theorem discovery (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (Spray.initiallyBlack s) P C) :
    8*peak v≤K+31*C :=
  checked.discovery Oct.checked h hp hk hc

end LangtonsAnt.Basin.Lace

#print axioms LangtonsAnt.Basin.Lace.T556.S0.v000
#print axioms LangtonsAnt.Basin.Lace.T556.S0.v001
#print axioms LangtonsAnt.Basin.Lace.T556.S0.v002
#print axioms LangtonsAnt.Basin.Lace.T556.S0.v003
#print axioms LangtonsAnt.Basin.Lace.T556.S0.v004
#print axioms LangtonsAnt.Basin.Lace.T556.S0.zero
#print axioms LangtonsAnt.Basin.Lace.T556.S0.complete
#print axioms LangtonsAnt.Basin.Lace.T556.S1.v000
#print axioms LangtonsAnt.Basin.Lace.T556.S1.v001
#print axioms LangtonsAnt.Basin.Lace.T556.S1.zero
#print axioms LangtonsAnt.Basin.Lace.T556.S1.complete
#print axioms LangtonsAnt.Basin.Lace.T556.closed
#print axioms LangtonsAnt.Basin.Lace.T556.small
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v000
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v001
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v002
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v003
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v004
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v005
#print axioms LangtonsAnt.Basin.Lace.T577.S0.v006
#print axioms LangtonsAnt.Basin.Lace.T577.S0.zero
#print axioms LangtonsAnt.Basin.Lace.T577.S0.complete
#print axioms LangtonsAnt.Basin.Lace.T577.S1.v000
#print axioms LangtonsAnt.Basin.Lace.T577.S1.v001
#print axioms LangtonsAnt.Basin.Lace.T577.S1.zero
#print axioms LangtonsAnt.Basin.Lace.T577.S1.complete
#print axioms LangtonsAnt.Basin.Lace.T577.closed
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v000
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v001
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v002
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v003
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v004
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v005
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v006
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v007
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v008
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v009
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v010
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v011
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v012
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v013
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v014
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v015
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v016
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v017
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v018
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v019
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v020
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v021
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v022
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v023
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v024
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v025
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v026
#print axioms LangtonsAnt.Basin.Lace.T677.S0.v027
#print axioms LangtonsAnt.Basin.Lace.T677.S0.zero
#print axioms LangtonsAnt.Basin.Lace.T677.S0.complete
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v000
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v001
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v002
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v003
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v004
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v005
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v006
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v007
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v008
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v009
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v010
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v011
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v012
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v013
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v014
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v015
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v016
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v017
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v018
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v019
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v020
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v021
#print axioms LangtonsAnt.Basin.Lace.T677.S1.v022
#print axioms LangtonsAnt.Basin.Lace.T677.S1.zero
#print axioms LangtonsAnt.Basin.Lace.T677.S1.complete
#print axioms LangtonsAnt.Basin.Lace.T677.closed
#print axioms LangtonsAnt.Basin.Lace.checked
#print axioms LangtonsAnt.Basin.Lace.first
#print axioms LangtonsAnt.Basin.Lace.second
#print axioms LangtonsAnt.Basin.Lace.fresh
#print axioms LangtonsAnt.Basin.Lace.cost
#print axioms LangtonsAnt.Basin.Lace.endpoint
#print axioms LangtonsAnt.Basin.Lace.any_window
#print axioms LangtonsAnt.Basin.Lace.diameter
#print axioms LangtonsAnt.Basin.Lace.limit
#print axioms LangtonsAnt.Basin.Lace.exact_mask
#print axioms LangtonsAnt.Basin.Lace.by_runs
#print axioms LangtonsAnt.Basin.Lace.discovery
