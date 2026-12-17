import BasinLeveeFlow

/-!
# The local 11-unit peak inequality

With a lower contact on both sides, a peak pays at least
11 plus the right junction's value minus the left's, in
units of one third of an actual query time. We only count
up to five visits. No conclusion is asserted for unoccupied
neighboring lows.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

variable {s : State} {q : Bool} {x y : Int}

theorem no_rise (a : Tip s q x y) (l : At s q (x-1) (y+1)) (r : At s q (x+1) (y-1))
    (h : ¬Five s q x y) : value s q (x+1) (y-1) ≤ value s q x y := by
  by_cases e : East s q x y
  · rw [e.value_eq,(e.transfer a r h).value_eq];decide
  by_cases w : Westward s q (x+1) (y-1)
  · rw [w.value_eq a.limits.2,(w.transfer a l h).value_eq a.limits.1];decide
  have t := (status a.limits.1).resolve_left (fun p => e p.2)
  have u := status a.limits.2
  rcases u with ⟨u,_⟩|⟨u,_⟩|⟨_,u⟩
  · omega
  · omega
  exact False.elim (w u)

theorem drop (a : Tip s q x y) (l : At s q (x-1) (y+1)) (r : At s q (x+1) (y-1))
    (h : ¬Heavy s q x y) : value s q (x+1) (y-1) + 2 ≤ value s q x y := by
  have p := pressure a l r h
  have e : ¬East s q x y := fun z => h (z.four a)
  have w : ¬Westward s q (x+1) (y-1) := fun z => h (z.four a)
  have t := (status a.limits.1).resolve_left (fun z => e z.2)
  have u := status a.limits.2
  rcases u with ⟨u,_⟩|⟨u,g⟩|⟨_,u⟩
  · omega
  · have d := p.resolve_right g
    have := (t.resolve_left (fun z => z.2 d)).1
    omega
  exact False.elim (w u)

theorem local_charge (a : Tip s q x y)
    (l : At s q (x-1) (y+1)) (r : At s q (x+1) (y-1)) :
    ∃ n : Nat, 3≤n ∧ n≤5 ∧ Credit n (Touch s q (x+1) (y+1)) ∧
      11 + value s q (x+1) (y-1) - value s q x y ≤ 3*(n:Int) := by
  by_cases h : Five s q x y
  · have := range s q x y
    have := range s q (x+1) (y-1)
    exact ⟨5,by decide,by decide,h,by omega⟩
  by_cases u : Heavy s q x y
  · have := no_rise a l r h
    exact ⟨4,by decide,by decide,u,by omega⟩
  obtain ⟨i,k,j,a₁,a₂,a₃,p,v,w⟩ := Marina.neighbors a l r
  have := drop a l r u
  refine ⟨3,by decide,by decide,⟨[i,k,j],by simp [a₁,a₂,a₃],rfl,?_⟩,by omega⟩
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;> assumption

end LangtonsAnt.Basin.Levee
