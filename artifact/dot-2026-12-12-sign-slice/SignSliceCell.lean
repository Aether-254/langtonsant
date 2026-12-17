import SignTraceYield

/-!
# Consecutive returns as mixed differences of distinct-site counts

All four intervals are half open. For the pair at a,a+n+1 the
largest count uses n+2 queries, so it includes the second site.
There is no truncated subtraction in the mixed identity.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem empty (s : State) (a : Nat) : size s a 0 = 0 := rfl

theorem step (s : State) (a n : Nat) :
    size s a (n+1) = size s a n + tick (First s a (a+n)) := by
  rw [count,count,tally]

theorem singleton (s : State) (a : Nat) : size s a 1 = 1 := by
  have he : First s a (a+0) := by intro i hi hj;omega
  rw [step s a 0,empty,tick_on he]

theorem step_options (s : State) (a n : Nat) :
    size s a (n+1)=size s a n ∨ size s a (n+1)=size s a n+1 := by
  rw [step]
  by_cases h : First s a (a+n)
  · exact .inr (by rw [tick_on h])
  exact .inl (by rw [tick_off h,Nat.add_zero])

theorem first_cut (h : a<j) : First s a j ↔
    First s (a+1) j ∧ (run s a).pos≠(run s j).pos := by
  constructor
  · intro he
    exact ⟨fun i hi hj => he i (by omega) hj,he a (Nat.le_refl _) h⟩
  rintro ⟨hx,hy⟩ i hi hj
  by_cases he : i=a
  · rwa [he]
  exact hx i (by omega) hj

theorem next_cut (h : a<j) : Next s a j ↔
    First s (a+1) j ∧ (run s a).pos=(run s j).pos := by
  constructor
  · intro he
    exact ⟨fun i hi hj hx => he.clear i hi hj (hx.trans he.same.symm),he.same⟩
  rintro ⟨hx,hy⟩
  exact ⟨h,hy,fun i hi hj he => hx i hi hj (he.trans hy)⟩

theorem branch (s : State) (h : a<j) :
    tick (First s a j) + tick (Next s a j) = tick (First s (a+1) j) := by
  rw [propext (first_cut h),propext (next_cut h)]
  by_cases he : (run s a).pos=(run s j).pos
  · rw [tick_off (show ¬(First s (a+1) j ∧ (run s a).pos≠(run s j).pos)
        from fun hh => hh.2 he),Nat.zero_add]
    exact congrArg tick (propext ⟨And.left,fun hh => ⟨hh,he⟩⟩)
  rw [tick_off (show ¬(First s (a+1) j ∧ (run s a).pos=(run s j).pos)
      from fun hh => he hh.2),Nat.add_zero]
  exact congrArg tick (propext ⟨And.left,fun hh => ⟨hh,he⟩⟩)

theorem mixed (s : State) (a n : Nat) :
    size s a (n+1) + size s (a+1) (n+1) =
    size s a (n+2) + size s (a+1) n + tick (Next s a (a+(n+1))) := by
  rw [step s a (n+1),step s (a+1) n,show a+1+n=a+(n+1) by omega]
  have := branch s (by omega : a<a+(n+1))
  omega

theorem zero_turn (s : State) (a : Nat) (h : (n+2)%4≠1) :
    size s a (n+1) + size s (a+1) (n+1) =
    size s a (n+2) + size s (a+1) n := by
  have hn : ¬Next s a (a+(n+1)) := by
    intro he
    have := Wall.clock he.same
    omega
  rw [mixed,tick_off hn,Nat.add_zero]

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
