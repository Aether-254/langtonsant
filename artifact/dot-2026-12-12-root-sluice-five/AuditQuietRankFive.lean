import QuietRankFive

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive

open RankUnion (book envelope)
open XorArea (support)

example (s : State) {a i : Nat} (ha : a<i) (hz : i<a+5) :
    (support s i).length=envelope s (book s [a,a+5]) i+fee s a :=
  interior_sum s ha hz

example (s : State) {a i : Nat} (ha : a<i) (hz : i<a+5) :
    envelope s (book s [a,a+5]) i<(support s i).length ↔ Missing s a :=
  inside_iff s ha hz

example (s : State) {a z i : Nat} (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    corrected s a z i=(support s i).length :=
  through_five s ha hz hg

example (s : State) (a : Nat) :
    Tubes.area (fun i => (support s i).length) a (a+6)=
      RankUnion.bill s (book s [a,a+5]) a (a+6)+4*fee s a :=
  total s a

example : fee ridge 4=1 ∧ fee trough 4=0 :=
  ⟨ridge_data.2.2.2.2.2,trough_data.2.2.2.2.2⟩

#print axioms remove
#print axioms changed
#print axioms fixed
#print axioms edge
#print axioms survives
#print axioms retained
#print axioms valid
#print axioms left
#print axioms right
#print axioms lower
#print axioms upper
#print axioms twice
#print axioms interior
#print axioms constant
#print axioms other_side
#print axioms other
#print axioms lips
#print axioms binary
#print axioms criterion
#print axioms count_path
#print axioms balance
#print axioms correction
#print axioms corrected_hue
#print axioms interior_sum
#print axioms inside_iff
#print axioms exact_five
#print axioms through_five
#print axioms determined
#print axioms hidden
#print axioms erased_first
#print axioms six
#print axioms total
#print axioms ridge_data
#print axioms trough_data
#print axioms examples
#print axioms blank_repeated

end LangtonsAnt.BlackCountBound.Sluice.RankFive
