import CapstanAbstract

/-!
# The seven integer support lines of the fresh crossing bill

The discrete clean tariff has marginal prices
1,2,3,4,4,4,5,5,7,7,7,7,7,11,11,...
Each neighboring pair of widths has a common support line.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def fee (n : Nat) := FreshPieces.due n+4*(n-13)

inductive Line : Nat → Nat → Prop where
  | one : Line 1 0
  | two : Line 2 1
  | three : Line 3 3
  | four : Line 4 6
  | five : Line 5 12
  | seven : Line 7 28
  | eleven : Line 11 80

theorem large (h : 8≤n) : fee n=7*n-28+4*(n-13) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  rw [fee,FreshPieces.due]
  omega

theorem small : fee 0=0 ∧ fee 1=1 ∧ fee 2=3 ∧ fee 3=6 ∧
    fee 4=10 ∧ fee 5=14 ∧ fee 6=18 ∧ fee 7=23 := by decide

theorem Line.support (l : Line b d) (n : Nat) : b*n≤fee n+d := by
  by_cases h : 8≤n
  · rw [large h]
    cases l <;> omega
  have g : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases l <;> decide

theorem tangent (n : Nat) : ∃ b d, Line b d ∧ b*n=fee n+d ∧ b*(n+1)=fee (n+1)+d := by
  by_cases h : 8≤n
  · rw [large h,large (show 8≤n+1 by omega)]
    by_cases m : n<13
    · exact ⟨7,28,.seven,by omega,by omega⟩
    exact ⟨11,80,.eleven,by omega,by omega⟩
  have g : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,.one,rfl,rfl⟩
  · exact ⟨2,1,.two,rfl,rfl⟩
  · exact ⟨3,3,.three,rfl,rfl⟩
  · exact ⟨4,6,.four,rfl,rfl⟩
  · exact ⟨4,6,.four,rfl,rfl⟩
  · exact ⟨4,6,.four,rfl,rfl⟩
  · exact ⟨5,12,.five,rfl,rfl⟩
  · exact ⟨5,12,.five,rfl,rfl⟩

#print axioms large
#print axioms small
#print axioms Line.support
#print axioms tangent
end LangtonsAnt.Foreland.Mooring
