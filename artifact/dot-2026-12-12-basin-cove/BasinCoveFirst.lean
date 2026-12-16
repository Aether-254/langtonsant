import BasinMarinaReport

/-!
# The first rank-r contact in a maximal run

All first occurrences below refer to actual natural times of
the original orbit, not to an abstract cyclic word. No adjacent
junction can be visited before the moment just preceding the
first low contact: a first white there must use one low port.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy

def Low (s : State) (q : Bool) (x r : Int) (m i : Nat) : Prop :=
  x≤(run s i).pos.1 ∧ (run s i).pos.1<x+m ∧ rank s q i=r

structure First (s : State) (q : Bool) (x r : Int) (m t : Nat) : Prop where
  link : Line s q x r m
  first : Low s q x r m t
  least : ∀ i, Low s q x r m i → t≤i

variable {s : State} {q : Bool} {x r u : Int} {i m t : Nat}

theorem select (a : Line s q x r m) (h : 1≤m) : ∃ t, First s q x r m t := by
  have c : Credit m (Low s q x r m) := a.chain.first
  obtain ⟨t,p,u⟩ := exists_first_nat _ (c.occupied (by omega))
  exact ⟨t,a,p,fun i v => Nat.le_of_not_gt fun lt => u _ lt v⟩

theorem First.seen (a : First s q x r m t) :
    Touch s q (run s t).pos.1 (r-(run s t).pos.1) t := by
  have hh := a.first.2.2
  unfold rank height at hh
  unfold Touch
  rw [show r-(run s t).pos.1=sign q (run s t).pos.2 by omega,sign_twice]

theorem First.mark (a : First s q x r m t) : Mark s q x (r-x) := by
  have e := a.first
  unfold Low at e
  exact (a.link.tip (t:=x) (by omega) (by omega)).limits.1.mark

theorem First.bound (a : First s q x r m t) (l : x-1≤u) (h : u≤x+m)
    (p : Touch s q u (r-u) i) : t≤i := by
  have hl : u≠x-1 := by
    intro e;subst u;exact a.link.west ⟨_,p⟩
  have hr : u≠x+m := by
    intro e;subst u;exact a.link.east ⟨_,p⟩
  apply a.least i
  unfold Low rank height
  unfold Touch at p
  simp only [p,sign_twice]
  omega

theorem First.quiet (a : First s q x r m t) (l : x≤u) (h : u≤x+m)
    (p : Touch s q u (r-u+1) i) : t≤i+1 := by
  have hm : Mark s q u (r-u) := by
    have d := a.mark
    cases q <;> simp [Mark,sign] at d ⊢ <;> omega
  have g := (a.link.expose l h).station hm
  obtain ⟨j,hj,jp⟩ := Pier.Hit.fresh (b:=readColor s i) ⟨p,rfl⟩ g.clear
  rcases (g.ports jp.here).1.mp jp.color with v | w
  · have := a.bound (i:=arm q j) (by omega) h v
    cases q <;> simp [arm] at this <;> omega
  unfold West at w
  rw [show r-u+1=r-(u-1) by omega] at w
  have := a.bound (by omega) (by omega) w
  cases q <;> simp [leg] at this <;> omega

theorem First.before (a : First s q x r m t) (e : EvenLayer s q x r m i) (h : i<t) :
    x+1≤(run s i).pos.1 ∧ (run s i).pos.1≤x+m ∧ rank s q i=r+2 := by
  rcases e with v|v
  · have := a.least _ v;omega
  exact v

end LangtonsAnt.Basin.Cove
