import BilateralMerge

/-!
# A necessary and sufficient finite test for simultaneous phases

No heading or absolute coordinate is held fixed. Every pair registered
by the test has a finite seed attaining its minimum cardinality and
minimum enclosing head-centered radius at the same time.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

def world (d : Direction) (p q : Point) := addPoint p (rotatePoint d q)

theorem world_iso (d : Direction) (p : Point) : Isometry (world d p) := by
  constructor
  · intro x y h
    cases d <;> apply Prod.ext <;> simp only [world,addPoint,rotatePoint,Prod.mk.injEq] at h ⊢ <;> omega
  · intro x y r
    cases d <;> simp only [Near,world,addPoint,rotatePoint] <;> omega

theorem world_board (d : Direction) (p : Point) (s : State) (q : Point) :
    (pose d p s).board (world d p q)=s.board q := by
  simp only [pose,translate,rotateState,world,subPoint_addPoint,rotatePoint_inverse]

theorem reverse_pose (d : Direction) (p : Point) (s : State) :
    reverseC (pose d p s)=pose d p (reverseC s) := by
  have eb : (reverseC (pose d p s)).board=(pose d p (reverseC s)).board := by
    funext q
    obtain ⟨x,rfl⟩ : ∃ x, world d p x=q :=
      ⟨rotatePoint (inverseRotation d) (subPoint q p),by
        rw [world,inverse_rotatePoint,addPoint_subPoint]⟩
    rw [world_board]
    change flip (pose d p s).board (world d p s.pos) (world d p x)=flip s.board s.pos x
    by_cases he : x=s.pos
    · subst x;rw [flip_same,flip_same,world_board]
    · rw [flip_other _ (fun e => he ((world_iso d p).injects e)),flip_other _ he,world_board]
  have ed : (reverseC (pose d p s)).dir=(pose d p (reverseC s)).dir := by
    change oppositeC (turn ((pose d p s).board (world d p s.pos)) (rotateDir d s.dir))=
      rotateDir d (oppositeC (turn (s.board s.pos) s.dir))
    rw [world_board,← rotateDir_turn,opp_turn]
  have hp : (reverseC (pose d p s)).pos=(pose d p (reverseC s)).pos := rfl
  generalize reverseC (pose d p s)=a at eb ed hp ⊢
  generalize pose d p (reverseC s)=b at eb ed hp ⊢
  cases a
  cases b
  simp only at eb ed hp
  rw [eb,ed,hp]

variable {s : State} {i j m r : Nat}

theorem canonical_frame (s : State) :
    ∃ B, s=pose s.dir s.pos (start B) := by
  let z := normalize s.dir s.pos s
  have hx : z.pos=(0,0) := by
    have hp : addPoint (negPoint s.pos) s.pos=(0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    change rotatePoint (inverseRotation s.dir) (addPoint (negPoint s.pos) s.pos)=_
    rw [hp,rotatePoint_zero]
  have hd : z.dir=.north := by
    change rotateDir (inverseRotation s.dir) s.dir=_
    exact (congrArg (rotateDir (inverseRotation s.dir)) (rotateDir_north s.dir).symm).trans
      (rotateDir_inverse _ _)
  have he : z=start z.board := by
    change z=State.mk z.board (0,0) .north
    rw [← hx,← hd]
  exact ⟨z.board,by rw [← he];exact (pose_normalize _ _ _).symm⟩

theorem posed_cycle (s : State) (d : Direction) (p : Point) (i : Nat) :
    Cycle (pose d p s) i ↔ Cycle s i := by
  simp only [Cycle,pose,translate_readColor,rotate_readColor]

theorem posed_twin (s : State) (d : Direction) (p : Point) (i j : Nat) :
    Twin (pose d p s) i j ↔ Twin s i j := by
  simp only [Twin,reverse_pose,posed_cycle]

theorem allowed (hi : i<104) (hj : j<104) (h : Twin s i j) : Safe i j := by
  obtain ⟨B,e⟩ := canonical_frame s
  have a : Twin (start B) i j := (posed_twin _ s.dir s.pos _ _).mp (Eq.mp (congrArg (fun z => Twin z i j) e) h)
  exact (no_conflict hi hj a).1

theorem lower (hi : i<104) (hj : j<104) (h : Twin s i j) (hf : Fits s m r) :
    Within (joint i j) (0,0) m r := by
  obtain ⟨B,e⟩ := canonical_frame s
  have a : Twin (start B) i j := (posed_twin _ s.dir s.pos _ _).mp (Eq.mp (congrArg (fun z => Twin z i j) e) h)
  have he : s.pos=world s.dir s.pos (0,0) := by
    rw [world,rotatePoint_zero,addPoint_zero]
  refine fit_lower (world_iso _ _) he (joint_nodup i j) ?_ hf
  intro q hq
  have hb := (no_conflict hi hj a).2 q hq
  exact (congrArg (fun z : State => z.board (world s.dir s.pos q)) e).trans
    ((world_board _ _ _ _).trans hb)

theorem compatibility (hi : i<104) (hj : j<104) :
    (∃ s : State, FiniteSupport s.board ∧ Twin s i j) ↔ Safe i j := by
  constructor
  · rintro ⟨s,_,h⟩
    exact allowed hi hj h
  · exact fun h => ⟨_,(pairSeed i j).finiteSupport,no_extra hi hj h⟩

theorem budgets (hi : i<104) (hj : j<104) (m r : Nat) :
    (∃ s : State, Twin s i j ∧ Fits s m r) ↔
      Safe i j ∧ Within (joint i j) (0,0) m r := by
  constructor
  · rintro ⟨s,h,hf⟩
    exact ⟨allowed hi hj h,lower hi hj h hf⟩
  · rintro ⟨h,hf⟩
    exact ⟨_,no_extra hi hj h,joint i j,hf,fun _ e => of_decide_eq_true e⟩

def wind (i : Nat) (d : Direction) := rotatePoint (orient i d) (-2,-2)

theorem law (hi : i<104) (h : Cycle s i) : HighwayFrom s 0 104 (wind i s.dir) := by
  let d := orient i s.dir
  let p := subPoint s.pos (rotatePoint d (dial i))
  let u := pose d p (run guide i)
  have ha : Cycle (run guide i) i := by
    intro k
    rw [read_after]
    exact highwaySeed_exact_reads _
  have hm : HighwayFrom (run guide i) 0 104 (-2,-2) := by
    intro k _
    simpa only [← run_add,← Nat.add_assoc] using guide_highway (i+k) (Nat.zero_le _)
  have hp : s.pos=u.pos := by
    change s.pos=addPoint (subPoint s.pos (rotatePoint d (dial i))) (rotatePoint d (run guide i).pos)
    rw [dial_eq hi]
    apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega
  have hd : s.dir=u.dir := by
    change s.dir=rotateDir d (run guide i).dir
    have he : (run guide i).dir=facing i := facing_check ⟨i,hi⟩
    rw [he]
    exact (orient_correct i s.dir).symm
  exact shared_highway (h.same_pose (ha.pose_cycle d p) hp hd) ((hm.rotate d).translate p)

theorem pair_law (hi : i<104) (hj : j<104) (h : Twin s i j) :
    HighwayFrom s 0 104 (rotatePoint s.dir (wind i .north)) ∧
    HighwayFrom (reverseC s) 0 104 (rotatePoint s.dir (wind j (incoming i))) := by
  obtain ⟨B,e⟩ := canonical_frame s
  have a : Twin (start B) i j := (posed_twin _ s.dir s.pos _ _).mp (Eq.mp (congrArg (fun z => Twin z i j) e) h)
  have hf : HighwayFrom (start B) 0 104 (wind i .north) := law hi a.1
  have hb := law hj a.2
  have hb' : (reverseC (start B)).dir=incoming i := by
    have he : B (0,0)=certifiedColor i := a.1 0
    simp only [reverseC,start,incoming,he]
  rw [hb'] at hb
  have back := (hb.rotate s.dir).translate s.pos
  change HighwayFrom (pose s.dir s.pos (reverseC (start B))) 0 104 _ at back
  rw [← reverse_pose,← e] at back
  refine ⟨?_,back⟩
  have fore := (hf.rotate s.dir).translate s.pos
  change HighwayFrom (pose s.dir s.pos (start B)) 0 104 _ at fore
  rwa [← e] at fore

end LangtonsAnt.Bilateral
