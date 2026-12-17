import BasinHeadgateHub

/-!
# An untouched exit junction forces two upper-hub approaches

One precedes the black entrance to the low square and one
precedes the earlier white visit to its peak. The two times
are real queries on one hub.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

def Demand (s : State) (q : Bool) (r z : Int) :=
  ∃ i j, i<j ∧ Hub s q r z i ∧ Hub s q r z j ∧
    Touch s q (z+1) (r-z+1) (i+1) ∧ Touch s q (z+1) (r-z+1) (j+1)

theorem exit (u : Turn s q z (r-z) (k+2)) (p : Via s q z (r-z) (!q) i) :
    (run s (i-1)).pos=(run s (k+3)).pos := by
  cases q
  · exact Eq.trans p u.up.here.symm
  have v := u.east.here
  rw [show r-z-1+1=r-z by omega] at v
  exact Eq.trans p v.symm

theorem demand (a : Tip s q z (r-z)) (u : Turn s q z (r-z) t)
    (f : ∀ j, (run s j).pos=(run s (t+1)).pos → t+1≤j) : Demand s q r z := by
  have h := u.time
  obtain ⟨k,rfl⟩ : ∃ k,t=k+2 := ⟨t-2,by omega⟩
  have p := u.corner
  rw [Nat.add_sub_cancel] at p
  have hp := p.pos a.limits.2.side
  have b := Buoy.prior hp (Dock.sides u).1 u.mid f
  obtain ⟨i,l,v⟩ := Dock.prior_peak a u b
  have hi := v.pos a.limits.2.side
  have g (n) (w : Touch s q (z+1) (r-z+1) n) (e : n≤k) : Hub s q r z (n-1) := by
    rcases reach a w with y|y
    · have := f _ (exit u y);omega
    exact y
  refine ⟨i-1,k-1,by omega,g i v (by omega),g k p (by omega),?_,?_⟩
  · rwa [show i-1+1=i by omega]
  rwa [show k-1+1=k by omega]

theorem outer (a : Tip s q z (r-z)) (v : EndFree s q z (r-z)) : Demand s q r z := by
  obtain ⟨t,h⟩ := a.low
  have u := a.turn h
  exact demand a u (u.first a v)

end LangtonsAnt.Basin.Headgate
