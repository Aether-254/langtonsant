import KeelsonReach

/-!
# Recovering horizontal delay after the northern and southern detours

The first westward halt at index eight controls early contacts.
Each of the three subsequent WAKE alternatives supplies a second
halt by index sixteen with the full horizontal delay.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

theorem halt (b : Wake.Remote s) :
    ∃ k q, k≤16 ∧ Pin s k q .west ∧ 2*q.1+20≤k := by
  cases b with
  | west a c _ => exact ⟨10,_,by decide,a,by omega⟩
  | side a _ => exact ⟨12,_,by decide,a,by decide⟩
  | deep a _ _ => exact ⟨16,_,by decide,a,by decide⟩

theorem detour (a : Wake.Lamps s) (b : Wake.Remote s) : Reach s 20 := by
  obtain ⟨k,q,l,p,g⟩ := halt b
  intro i u
  by_cases m : k≤i
  · exact .inr (travel p g m)
  by_cases h : 8≤i
  · have w := travel (D:=16) a.retreat.1 (by decide) h
    exact .inl (by omega)
  by_cases x : i=0
  · rw [x,a.zero.atP];exact .inl (by decide)
  have v := a.retreat.2.2 i (by omega) (by omega)
  omega

theorem general (z : Span f r t u o p) (l : t+20≤u) :
    Reach (viewed f.toState t r o) 20 := by
  rcases Wake.cases_of_high z.first with h|h|h
  · obtain ⟨a,b⟩ := Wake.light z.first h
    rcases Wake.gaps z h with ⟨_,m,_⟩|⟨w,_⟩
    · omega
    exact detour a (Wake.detour a b w)
  · exact sweep (Rudder.armed z.first h)
  have w := (Yard.exact_ten z h).1
  omega

#print axioms halt
#print axioms detour
#print axioms general
end LangtonsAnt.Pigment.Keelson
