import LowCorners
import LowFloor
import HammingEscape

/-!
# Every orbit eventually has at least five black cells

If four-mark snapshots were cofinal, their persistent core would be
empty. Remote blockers in the two directions of the blank comparison
path would force a four-corner configuration enclosing the seed. On
running backward, the first obstacle would have to be a late corner
contact whose black turn stayed inside that same rectangle. The
certified blank turn word and trace-hull confinement rule this out.
-/
namespace LangtonsAnt.LowBlack
open TraceHull

theorem Cluster.no_four {s : State} (c : Cluster s 4) (hf : FiniteSupport s.board) : False := by
  have hl := Hamming.cluster_four c
  have he : c.marks = [] := List.length_eq_zero_iff.mp (by omega)
  have ha : c.core = whiteAt c.pos c.dir := by simp [core,he,whiteAt]
  obtain ⟨R,hR⟩ := c.fenced hf
  obtain ⟨xs,hx⟩ := hf
  obtain ⟨D,hD⟩ := radius_list ((back s).pos :: (back c.core).pos :: xs)
  let B := R+D
  have hr : R ≤ B := by dsimp only [B];omega
  have hb : D ≤ B := by dsimp only [B];omega
  obtain ⟨J,hJ⟩ := blank_opposed c.pos c.dir B
  rw [← ha] at hJ
  obtain ⟨n,hn,i,hi,j,hj,hjn,hp,hq⟩ := c.first_behind ⟨xs,hx⟩ he (J+12184)
  let p := (run c.core i).pos
  let q := (run (back c.core) j).pos
  have ho : Opposed B q p := (hJ i (by omega) j (by omega)).symm
  have hsmall (z : Point) (hz : z ∈ (back s).pos :: (back c.core).pos :: xs) :
      Box q p z := by
    obtain ⟨hz₁,hz₂⟩ := hD z hz
    exact ho.inside (by omega) (by omega)
  let v := back (run s n)
  have hpos : v.pos = (back c.core).pos := by
    simp only [v,back,core,(c.pose n hn).1,(c.pose n hn).2]
  have hdir : v.dir = (back c.core).dir := congrArg TimeReversal.oppositeC (c.pose n hn).2
  have hw : whiteAt (back c.core).pos (back c.core).dir = back c.core := by
    rw [ha];rfl
  apply no_corner_contact (s := v) (n := n) (i := j) (q := p)
    hpos hdir (by rw [hw];exact hq) (by omega) hjn
  intro z hz
  rw [hw]
  have hs : run v n = back s := back_run _ _
  rw [hs] at hz
  rcases hz with hz | hz | hz
  · exact hsmall z (by simp [hz,hpos])
  · exact hsmall z (by simp [hz])
  · change (run s n).board z ≠ s.board z at hz
    by_cases hm : (run s n).board z = true
    · exact hR.box hr hn ho hq.1 hp hm
    · have h₀ : s.board z = true := by
        cases ht : s.board z <;> cases ht' : (run s n).board z <;> simp [ht,ht'] at hz hm ⊢
      exact hsmall z (by simp [hx z h₀])

theorem finite_of_few {s : State} {n k : Nat} (h : Few (run s n) k) :
    FiniteSupport s.board := by
  obtain ⟨xs,_,hx⟩ := h
  obtain ⟨ys,_,hy⟩ := BoardTrace.run_cover s n
  refine ⟨xs ++ ys,fun p hp => List.mem_append.mpr ?_⟩
  by_cases he : s.board p = (run s n).board p
  · exact Or.inl (hx p (he ▸ hp))
  · exact Or.inr (hy p he)

/-- There is no restriction on the initial pose or board. -/
theorem eventual_five (s : State) : Floor s 5 := by
  by_cases hf : FiniteSupport s.board
  · exact floor_of_no_cluster hf (fun c => c.no_four hf)
  · exact ⟨0,fun n _ xs hx => Nat.lt_of_not_le fun hl =>
      hf (finite_of_few (n := n) (k := 4) ⟨xs,hl,hx⟩)⟩

end LangtonsAnt.LowBlack
