import BasinHeadgateOrder

/-!
# Disjoint charging of two internal hubs

If the downstream peak has three already obliged exits, every
query of the hub is free. With just two obliged exits, two
distinct hub arrivals still force at least one free query.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

def Served (s : State) (q : Bool) (x r : Int) (m : Nat) (z : Int) (i : Nat) :=
  EvenLayer s q x r m i ∧ Hub s q r z (i+1)

theorem overload (a : Tip s q z (r-z)) (b : NextLow q z w)
    (f : ¬Heavy s q w (r-w)) (t : Tied s q r w n)
    (v : Credit d (Served s q x r m z)) (h : n+d=4) : False := by
  apply f
  unfold Heavy
  rw [←h]
  apply Credit.join t v
  · exact fun _ p => p.1
  · exact fun _ p => (feed a b p.2 p.1).1
  exact fun _ p g => (feed a b g.2 g.1).2 p.2

theorem free (e : Cell s q x r m i) (h : Hub s q r z i)
    (b : ¬Bonus s q x r m i) : ∃ j,j+1=i ∧ Served s q x r m z j := by
  apply Classical.byContradiction
  intro n
  apply b
  refine ⟨?_,?_,?_⟩
  · unfold OddLayer;unfold Cell at e;omega
  · unfold Fence;unfold Cell at e;omega
  intro j p t
  exact n ⟨j,t,p,by rwa [t]⟩

theorem one (a : Tip s q z (r-z)) (b : NextLow q z w)
    (v : ∀ i, Hub s q r z i → Cell s q x r m i)
    (p : Demand s q r z) (t : Tied s q r w 2) (f : ¬Heavy s q w (r-w)) :
    Pay s q x r m z 1 := by
  obtain ⟨i,j,l,u,h,_,_⟩ := p
  suffices g : ∃ i, Bonus s q x r m i ∧ Hub s q r z i by
    obtain ⟨k,g⟩ := g
    exact ⟨[k],by simp,rfl,fun i e => (List.mem_singleton.mp e).symm ▸ g⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨k,lk,e⟩ := free (v _ u) u (fun q => n ⟨i,q,u⟩)
  obtain ⟨d,ld,g⟩ := free (v _ h) h (fun q => n ⟨j,q,h⟩)
  have pair : Credit 2 (Served s q x r m z) := by
    refine ⟨[k,d],by simp;omega,rfl,?_⟩
    intro j w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl
    · exact e
    exact g
  exact overload a b f t pair rfl

theorem every (a : Tip s q z (r-z)) (b : NextLow q z w)
    (v : ∀ i, Hub s q r z i → Cell s q x r m i)
    (t : Tied s q r w 3) (f : ¬Heavy s q w (r-w)) (h : Hub s q r z i) :
    Bonus s q x r m i := by
  apply Classical.byContradiction
  intro n
  obtain ⟨k,_,e⟩ := free (v _ h) h n
  have single : Credit 1 (Served s q x r m z) :=
    ⟨[k],by simp,rfl,fun j b => (List.mem_singleton.mp b).symm ▸ e⟩
  exact overload a b f t single rfl

end LangtonsAnt.Basin.Headgate
