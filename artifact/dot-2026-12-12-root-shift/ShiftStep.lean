import RootNine

/-!
# Geometric confinement between frequent returns

If every block of 31 consecutive queries meets p, a query at
least 16 places away from either end is at most 14 steps from
a visit. Each coordinate then differs from p by at most seven.
-/

namespace LangtonsAnt.RangePower.Root.Shift

private theorem paired_step (s : State) :
    ((run s 2).pos.1 = s.pos.1+1 ∨ (run s 2).pos.1+1=s.pos.1) ∧
    ((run s 2).pos.2 = s.pos.2+1 ∨ (run s 2).pos.2+1=s.pos.2) := by
  have h (p : Point) (d : Direction) (b : Bool) :
      ((move (move p d) (turn b d)).1=p.1+1 ∨ (move (move p d) (turn b d)).1+1=p.1) ∧
      ((move (move p d) (turn b d)).2=p.2+1 ∨ (move (move p d) (turn b d)).2+1=p.2) := by
    cases d <;> cases b <;> simp [turn,Direction.left,Direction.right,move] <;> omega
  exact h s.pos (step s).dir ((step s).board (step s).pos)

theorem paired (s : State) (d : Nat) :
    (run s (2*d)).pos.1 ≤ s.pos.1+d ∧ s.pos.1 ≤ (run s (2*d)).pos.1+d ∧
    (run s (2*d)).pos.2 ≤ s.pos.2+d ∧ s.pos.2 ≤ (run s (2*d)).pos.2+d ∧
    ((run s (2*d)).pos.1 - s.pos.1 - d)%2=0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, run_add]
    have := paired_step (run s (2*d))
    omega

theorem close (s : State) {i j : Nat} (h : i≤j) (he : j≤i+14) :
    (run s i).pos.1 ≤ (run s j).pos.1+7 ∧ (run s j).pos.1 ≤ (run s i).pos.1+7 ∧
    (run s i).pos.2 ≤ (run s j).pos.2+7 ∧ (run s j).pos.2 ≤ (run s i).pos.2+7 := by
  let d := (j-i)/2
  have hm := paired (run s i) d
  have hd : d≤7 := by unfold d;omega
  by_cases hj : j=i+2*d
  · rw [hj,run_add];omega
  · have ht : j=i+2*d+1 ∧ d<7 := by unfold d at *;omega
    have hu := Mouth.Pocket.Ten.unit_step (run s i) (2*d)
    unfold Mouth.Pocket.Ten.Track.UnitMove Mouth.Pocket.Ten.trace at hu
    rw [ht.1,Nat.add_assoc,run_add];omega

theorem separated (s : State) {i j : Nat}
    (hp : (run s i).pos = (run s j).pos) (hl : i+30≤j) : i+32≤j := by
  by_cases hh : j = i + 30
  · rw [hh,run_add] at hp
    have ht := (paired (run s i) 15).2.2.2.2
    change ((run (run s i) 30).pos.1 - (run s i).pos.1 - 15)%2=0 at ht
    rw [← hp] at ht
    omega
  by_cases hh' : j = i + 31
  · rw [hh',run_add] at hp
    exact False.elim (Lines.odd_return (run s i) 15 hp.symm)
  omega

def Meets (s : State) (n : Nat) (p : Point) (L : Nat) :=
  ∀ i, i+L≤n → ∃ j, i≤j ∧ j<i+L ∧ (run s j).pos=p

variable {s : State} {n i : Nat} {p : Point}

theorem near (hm : Meets s n p 31) (hi : 16≤i) (hj : i+17≤n) :
    ∃ j, i ≤ j+14 ∧ j ≤ i+14 ∧ (run s j).pos=p := by
  obtain ⟨j,h₁,h₂,hp⟩ := hm (i-15) (by omega)
  by_cases hlo : i > j+14
  · obtain ⟨k,h₃,h₄,hq⟩ := hm (i-14) (by omega)
    refine ⟨k,by omega,?_,hq⟩
    apply Nat.le_of_not_gt
    intro ht
    have := separated s (hp.trans hq.symm) (by omega)
    omega
  by_cases hhi : j > i+14
  · obtain ⟨k,h₃,h₄,hq⟩ := hm (i-16) (by omega)
    refine ⟨k,?_,by omega,hq⟩
    apply Nat.le_of_not_gt
    intro ht
    have := separated s (hq.trans hp.symm) (by omega)
    omega
  exact ⟨j,by omega,by omega,hp⟩

theorem inside (hm : Meets s n p 31) (hi : 16≤i) (hj : i+17≤n) :
    (run s i).pos.1 ≤ p.1+7 ∧ (run s i).pos.2 ≤ p.2+7 := by
  obtain ⟨j,ht,hu,rfl⟩ := near hm hi hj
  rcases Nat.le_total i j with h|h
  · have := close s h hu;omega
  · have := close s h ht;omega

end LangtonsAnt.RangePower.Root.Shift
