import QuietRankRigid

/-!
# A strict improvement on three sites of a finite-board orbit

At snapshot 15 the selected changed sites have radii 6,6,2.
The height vector is 8,6,2, of sum 16. The sum of radii is 14;
the square law plus any one threshold's gain reaches at most 15.
The area inequality here is a lower bound, not equality.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open HueArea (Uniform)

def exampleBoard : FiniteState :=
  ⟨[(0,-1),(-1,-1),(-2,0),(-3,1),(-4,2),(-5,3)],(0,0),.north⟩
def exampleSites : List Point := [(0,0),(0,-2),(-4,2)]
def sample := exampleBoard.toState

theorem example_trace : (run sample 15).pos=(-6,3) ∧ Sheet sample 15 exampleSites := by
  rw [sample,←exampleBoard.toState_run]
  refine ⟨by decide,?_⟩
  refine ⟨by decide,?_,?_⟩
  · intro p hp q hq
    simp [exampleSites] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> decide
  · intro p hp
    rw [←exampleBoard.toState_run]
    simp [exampleSites] at hp
    rcases hp with rfl|rfl|rfl <;> decide

theorem example_radii : (exampleSites.map (radius sample 15))=[6,6,2] := by
  simp only [exampleSites,List.map_cons,List.map_nil,radius,HueArea.distance,example_trace.1]
  decide

theorem example_bill :
    moment sample 15 exampleSites=14 ∧ price sample 15 exampleSites=16 := by
  constructor
  · rw [moment,example_radii]
    decide
  simp only [price,exampleSites,List.length_cons,List.length_nil,bill,height,peak,
    List.foldr_cons,List.foldr_nil,request,size,cohort,radius,HueArea.distance,example_trace.1]
  decide

theorem example_single (D : Nat) :
    exampleSites.length*exampleSites.length+fee sample 15 exampleSites D≤15 := by
  simp only [exampleSites,List.length_cons,List.length_nil,fee,size,cohort,radius,
    HueArea.distance,example_trace.1]
  by_cases h : D≤2
  · have : D≤6 := by omega
    simp [BoardTrace.coord,h,this,premium]
    omega
  by_cases h₁ : D≤6
  · simp [BoardTrace.coord,h,h₁,premium]
    omega
  simp [BoardTrace.coord,h,h₁,premium]

theorem example_area : 64≤volume sample 15 exampleSites := by
  have := bound example_trace.2
  rw [example_bill.2] at this
  exact this

end LangtonsAnt.BlackCountBound.Sluice.RankArea
