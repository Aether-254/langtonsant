import BasinSluiceCell

/-!
# The first participating query before the first low stands alone

An immediate second peak would turn black at an internal
hub. A prior white query of that hub would use a participating
neighbor. It cannot use the first peak from the other side
because the incoming and outgoing hubs of a peak differ.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

def Earliest (s : State) (q : Bool) (x r : Int) (m d : Nat) :=
  EvenLayer s q x r m d ∧ ∀ i, EvenLayer s q x r m i → d≤i

theorem earliest_bonus (a : Line s q x r m) (v : Earliest s q x r m d) :
    Bonus s q x r m (d-1) := by
  apply start a v.1
  have := length a v.1
  intro b
  have := v.2 _ b
  omega

theorem first_stop (a : First s q x r m t) (v : Earliest s q x r m d)
    (l : d+2<t) : ¬EvenLayer s q x r m (d+2) := by
  intro z
  have hub : Cell s q x r m (d+1) := link a v.1 z l
  have black : readColor s (d+1)=true := by
    have g := legs a hub
    cases c : readColor s (d+1)
    · rw [c] at g
      exact False.elim (g.mpr z v.1)
    rfl
  have hc : Clear s (run s (d+1)).pos.1 := by
    have b := hub.1
    exact fun _ e => a.link.chain.blank _ (by omega)
  have h : Pier.Hit s q (run s (d+1)).pos.1 (r+2-(run s (d+1)).pos.1) (d+1) true :=
    ⟨here hub,black⟩
  obtain ⟨j,b,p⟩ := h.fresh hc
  have ne := p.diff h
  have same_pos := p.here.trans h.here.symm
  have alt := legs a (same hub same_pos)
  rw [p.color] at alt
  have lb : d≤j+1 := by
    by_cases c : EvenLayer s q x r m (j-1)
    · have := v.2 _ c;omega
    exact v.2 _ (alt.mp c)
  have nk : d≠j := by
    intro eq
    have f := (same hub same_pos).2.2
    have e := (a.before v.1 (by omega)).2.2
    rw [eq] at e
    omega
  have inner := (incoming a v.1 (by omega)).2
  have outer := (outgoing a v.1 l).2
  have eq := congrArg Prod.fst same_pos
  rw [show j=d-1 by omega] at eq
  unfold lead at inner outer
  cases q <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at inner outer <;> omega

end LangtonsAnt.Basin.Sluice
