import QuietFiveArea

/-!
# Checked examples for both orders of the repeated hue

In both examples the repeated-hue queries are at distinct
sites and the endpoint masses in that hue agree. The positive
example starts at a site still matching the reference; the
other starts on a previously changed site.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RankUnion (mass envelope)
open XorArea (support)

def ridge : State :=
  FiniteState.toState ⟨[(0,-1),(0,-2),(1,-2)],(0,0),.north⟩

def trough : State :=
  FiniteState.toState ⟨[(0,1)],(0,0),.north⟩

theorem ridge_data :
    (run ridge 4).pos≠(run ridge 8).pos ∧
    (run ridge 4).pos∉support ridge 4 ∧
    mass ridge (tone ridge 4) 4=1 ∧
    mass ridge (tone ridge 4) 5=2 ∧
    mass ridge (tone ridge 4) 9=1 ∧ fee ridge 4=1 := by decide

theorem trough_data :
    (run trough 4).pos≠(run trough 8).pos ∧
    (run trough 4).pos∈support trough 4 ∧
    mass trough (tone trough 4) 4=1 ∧
    mass trough (tone trough 4) 5=0 ∧
    mass trough (tone trough 4) 9=1 ∧ fee trough 4=0 := by decide

theorem examples (i : Nat) (ha : 4<i) (hz : i<9) :
    (support ridge i).length=envelope ridge (samples ridge 4) i+1 ∧
    (support trough i).length=envelope trough (samples trough 4) i := by
  have hr := interior_sum ridge ha hz
  have ht := interior_sum trough ha hz
  rw [ridge_data.2.2.2.2.2] at hr
  rw [trough_data.2.2.2.2.2,Nat.add_zero] at ht
  exact ⟨hr,ht⟩

theorem blank_repeated :
    (run blank 0).pos=(run blank 4).pos ∧ fee blank 0=1 ∧ corrected blank 0 5 1=1 := by
  refine ⟨by decide,by decide,?_⟩
  rw [exact_five blank (by decide) (by decide),RankUnion.counterexample.2]

end LangtonsAnt.BlackCountBound.Sluice.RankFive
