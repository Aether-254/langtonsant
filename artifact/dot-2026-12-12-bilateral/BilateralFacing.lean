import BilateralTwin

/-!
# Equality in the bilateral overlap bound

In the 28-read case the two clocks have the same offset 49. Both
therefore reach canonical phase zero for the first time after
55 updates in their respective time directions. The outward drifts
are opposite in the physical grid.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset

variable {s r : State} {v : Point} {i : Nat}

theorem Cycle.pose_cycle (h : Cycle s i) (d : Direction) (p : Point) :
    Cycle (pose d p s) i := by
  intro k
  rw [pose,translate_readColor,rotate_readColor,h]

theorem Cycle.same_pose (a : Cycle s i) (b : Cycle r i)
    (hp : s.pos=r.pos) (hd : s.dir=r.dir) (j : Nat) :
    (run s j).pos=(run r j).pos ∧ (run s j).dir=(run r j).dir := by
  have hc : ∀ k, readColor s k=readColor r k := fun k => (a k).trans (b k).symm
  have he := run_coupling hp hd hc j
  exact ⟨he.1,he.2.1⟩

theorem anchor_dir (d : Direction) : d=rotateDir d.right .west := by
  cases d <;> rfl

theorem opp_turn (r d : Direction) : oppositeC (rotateDir r d)=rotateDir r (oppositeC d) := by
  cases r <;> cases d <;> rfl

theorem reverse_pose_at (s r : State) (d : Direction) (p : Point) (k : Nat)
    (h : ∀ j, (run s j).pos=(run (pose d p r) j).pos ∧
      (run s j).dir=(run (pose d p r) j).dir) :
    (reverseC (run s k)).pos=(pose d p (reverseC (run r k))).pos ∧
    (reverseC (run s k)).dir=(pose d p (reverseC (run r k))).dir := by
  have x := (h k).1
  have y := (h (k+1)).2
  rw [pose_run] at x y
  exact ⟨x,(congrArg oppositeC y).trans (opp_turn d (run r (k+1)).dir)⟩

theorem opposed (h : Overlap s 27) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom s 0 104 v ∧
      HighwayFrom (reverseC (run s 27)) 0 104 (negPoint v) := by
  obtain ⟨a,b⟩ := extremal_cycles h
  let d := s.dir.right
  let p := s.pos
  let v := rotatePoint d (-2,-2)
  have hp : s.pos=(pose d p twin.toState).pos := by
    change p=addPoint p (rotatePoint d (0,0))
    rw [rotatePoint_zero,addPoint_zero]
  have hd : s.dir=(pose d p twin.toState).dir := anchor_dir _
  have eq := a.same_pose (direct_cycle.pose_cycle d p) hp hd
  refine ⟨v,diagonal_rotated_southwest d,
    shared_highway eq ((direct_highway.rotate d).translate p),?_⟩
  obtain ⟨hp',hd'⟩ := reverse_pose_at s twin.toState d p 27 eq
  have eq' := b.same_pose (reflected_highway.2.pose_cycle d p) hp' hd'
  have ev : negPoint v=rotatePoint d (2,2) := by
    unfold v
    cases d <;> decide
  rw [ev]
  exact shared_highway eq' ((reflected_highway.1.rotate d).translate p)

theorem first_zero (h : HighwayFrom s 0 104 v) (hc : Cycle s 49) :
    Canonical s 55 ∧ StandardHighwayFrom s 55 v := by
  have hs : StandardHighwayFrom s 55 v := by
    refine ⟨fun k _ => h k (Nat.zero_le _),?_⟩
    intro k
    rw [hc,standardColor_eq_certifiedColor]
    unfold certifiedColor
    rw [show (49+(55+k))%104=k%104 by omega]
  exact ⟨canonical_earliest (tail_of_cycle h hc (by decide)).1 hs (by decide),hs⟩

theorem extremal (h : Overlap s 27) :
    Canonical s 55 ∧ Canonical (reverseC (run s 27)) 55 ∧
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s 55 v ∧
      StandardHighwayFrom (reverseC (run s 27)) 55 (negPoint v) := by
  obtain ⟨a,b⟩ := extremal_cycles h
  obtain ⟨v,hv,hf,hb⟩ := opposed h
  obtain ⟨f,fs⟩ := first_zero hf a
  obtain ⟨r,rs⟩ := first_zero hb b
  exact ⟨f,r,_,hv,fs,rs⟩

end LangtonsAnt.Bilateral
