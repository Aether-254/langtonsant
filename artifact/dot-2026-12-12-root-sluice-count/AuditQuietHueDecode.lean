import QuietHueDecode

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode

open RankUnion (origin)
open XorArea (support)

example (s : State) {a z i : Nat} (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    read (origin s) (counts s a) (counts s z) a z i (hit s a)=counts s i :=
  decoding s ha hz hg

example (s : State) {a z i : Nat} (ha : a≤i) (hz : i≤z) (hg : z≤a+4) :
    answer (origin s) (counts s a) (counts s z) a z i false=(support s i).length :=
  short s ha hz hg false

example (s : State) (a : Nat) :
    answer (origin s) (counts s a) (counts s (a+5)) a (a+5) (a+2) (hit s a)=
      (support s (a+2)).length :=
  correct s (by omega) (by omega) (by omega)

example (predict : Dossier → Nat → Nat) :
    ∃ f : FiniteState, predict (record f.toState 5 10) 6≠(support f.toState 6).length :=
  ambiguity predict

example : answer ((true,true),true) (fun _ => 0) (fun C =>
    if C=(true,true) then 0 else 1) 0 5 1 false=1 := by decide

#print axioms rotation
#print axioms aligned
#print axioms slot
#print axioms visits
#print axioms range
#print axioms unqueried
#print axioms finished
#print axioms once
#print axioms middle_eq
#print axioms repeated
#print axioms correct_hue
#print axioms decoding
#print axioms correct
#print axioms middle_gap
#print axioms local_gap
#print axioms loss
#print axioms sensitive
#print axioms usable
#print axioms same
#print axioms indistinguishable
#print axioms difference
#print axioms ambiguity
#print axioms safe
#print axioms short
#print axioms possibilities
#print axioms measured
#print axioms gap_area

end LangtonsAnt.BlackCountBound.Sluice.HueDecode
