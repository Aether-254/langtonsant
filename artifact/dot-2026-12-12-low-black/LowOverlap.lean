import LowFloor

/-!
# A single finite, one-sided singleton test

Normalize the pose, then pair obstacle positions by the half-turn about
the incoming edge midpoint. Time reversal exchanges the pair. At most
one forward corner-escape test is needed per two-sided blank hit pair.
-/
namespace LangtonsAnt.LowBlack
open Cluster TimeReversal

theorem corner_pose {s : State} (h : CornerEscape s) (r : Direction) (p : Point) :
    CornerEscape (pose r p s) := by
  intro R
  obtain ⟨T,hT⟩ := h (R+p.1.natAbs+p.2.natAbs)
  refine ⟨T,fun n hn => ?_⟩
  have := hT n hn
  rw [pose_run]
  cases r <;> simp only [Outside,pose,translate,rotateState,rotatePoint,addPoint] at this ⊢ <;>
    omega

theorem back_pose (r : Direction) (p : Point) (s : State) :
    back (pose r p s) = pose r p (back s) := by
  have ho (d : Direction) : oppositeC (rotateDir r d) = rotateDir r (oppositeC d) := by
    cases r <;> cases d <;> rfl
  simp only [back,pose,translate,rotateState,move_addPoint,rotatePoint_move,ho]

theorem one_pose (p : Point) (d : Direction) (q : Point) :
    one p d q =
      pose d p (one (0,0) .north (rotatePoint (inverseRotation d) (subPoint q p))) := by
  simp only [one,pose,translate,rotateState,rotatePoint_zero,addPoint_zero,rotateDir_north,
    State.mk.injEq,and_true]
  funext x
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h]
  · intro h
    have he := congrArg (fun z => addPoint p (rotatePoint d z)) h
    simpa using he

/-- Half-turn centered at (0,-1/2), with no fixed lattice points. -/
def mate (q : Point) : Point := (-q.1,-q.2-1)

theorem mate_twice (q : Point) : mate (mate q) = q := by
  apply Prod.ext <;> simp only [mate] <;> omega

theorem back_one (q : Point) : back (one (0,0) .north q) =
    pose .south (0,-1) (one (0,0) .north (mate q)) := by
  change one (0,-1) .south q = _
  have eq : rotatePoint (inverseRotation .south) (subPoint q (0,-1)) = mate q := by
    apply Prod.ext <;> simp only [rotatePoint,subPoint,mate,inverseRotation] <;> omega
  exact (one_pose (0,-1) .south q).trans (by rw [eq])

theorem back_hit (q : Point) : Hits (back blank) q ↔ Hits blank (mate q) := by
  have he : back blank = pose .south (0,-1) blank := rfl
  rw [he]
  apply exists_congr
  intro n
  rw [pose_run]
  simp only [pose,translate,rotateState,rotatePoint,addPoint,mate,Prod.ext_iff]
  omega

def Representative (q : Point) : Prop :=
  0 ≤ q.2 ∧ Hits blank q ∧ Hits blank (mate q)

theorem representatives_finite :
    ∃ xs : List Point, ∀ q, q ∈ xs ↔ Representative q := by
  classical
  obtain ⟨xs,hx⟩ := overlap_finite (0,0) .north
  refine ⟨xs.filter (fun q => decide (Representative q)),fun q => ?_⟩
  rw [List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => hx q h.2.1 ((back_hit q).mpr h.2.2)

/-- Only the upper representative of each common-hit pair is tested,
and only in the forward time direction. -/
def HalfTest : Prop :=
  ∀ q, Representative q → CornerEscape (one (0,0) .north q)

theorem corner_pair (h : HalfTest) (q : Point) :
    CornerEscape (one (0,0) .north q) ∨ CornerEscape (back (one (0,0) .north q)) := by
  apply overlap_suffices
  intro ha hb
  have hm := (back_hit q).mp hb
  by_cases hy : 0 ≤ q.2
  · exact Or.inl (h q ⟨hy,ha,hm⟩)
  · right
    rw [back_one]
    apply corner_pose
    exact h _ ⟨by simp only [mate]; omega,hm,by rw [mate_twice];exact ha⟩

theorem eventual_four_of_half {s : State} (hf : FiniteSupport s.board) (h : HalfTest) :
    Floor s 4 := by
  apply floor_of_one_escape hf
  intro p d q
  rw [one_pose,back_pose]
  exact (corner_pair h _).imp (fun he => corner_pose he d p) (fun he => corner_pose he d p)

theorem finite_test :
    ∃ xs : List Point, (∀ q, q ∈ xs ↔ Representative q) ∧
      ((∀ q ∈ xs, CornerEscape (one (0,0) .north q)) →
        ∀ s : State, FiniteSupport s.board → Floor s 4) := by
  obtain ⟨xs,hx⟩ := representatives_finite
  exact ⟨xs,hx,fun h _ hf => eventual_four_of_half hf (fun q hq => h q ((hx q).mpr hq))⟩

end LangtonsAnt.LowBlack
