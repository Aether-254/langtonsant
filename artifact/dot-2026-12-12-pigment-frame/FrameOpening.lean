import FrameAperture

/-!
# Opening the shutter

In a late standard frame all displayed points, the virtual bound
and both candidate heads fit between clipped levels a+b-3 and
a+b+10. The gap is at most 13, just too small for a rejected pass.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette BoardTrace
set_option maxHeartbeats 0
variable {s t : FiniteState} {a b : Int} {C n : Nat} {ps : List Point} {v : Point}

def Good (ps : List Point) (a b : Int) (p : Point) : Prop :=
  a+b-3≤lower (gate ps) p ∧ (gate ps≤p.1 → upper (gate ps) p≤a+b+10)

theorem good_of_weight {p : Point} (lo : a+b-3≤weight p) (hi : weight p≤a+b+10) :
    Good ps a b p := by
  unfold Good lower upper
  unfold weight at lo hi
  omega

theorem Aperture.good_bound (h : Aperture ps a b) : Good ps a b (bound ps) := by
  unfold Aperture at h
  simp only [Good,bound,lower,upper,gate]
  omega

theorem Gallery.good_black (g : Gallery s t C a b) (h : Corner t ps)
    (p : Point) (hp : p∈ps) : Good ps a b p := by
  rcases g.black _ (h.sub hp) with old|⟨_,u⟩
  · have e := g.aperture h
    have f := g.farther
    unfold Aperture at e
    have x : p.1.natAbs≤C := Nat.le_trans (Nat.le_max_left _ _) old
    have y : p.2.natAbs≤C := Nat.le_trans (Nat.le_max_right _ _) old
    unfold Good lower upper gate
    omega
  unfold Lane at u
  exact good_of_weight (by omega) (by omega)

theorem Gallery.grade (g : Gallery s t C a b) (h : Corner t ps)
    (d : Int) : Frame.grade ps (orient d (middle t.toState)).1=true := by
  let v := (orient d (middle t.toState)).1
  have e := candidate_close t d
  have near : weight t.pos-1≤weight v ∧ weight v≤weight t.pos+1 := e.2.2
  have k := g.pose
  unfold Box at k
  have gv : Good ps a b v := good_of_weight (by omega) (by omega)
  have all (p : Point) (hp : p∈shown ps v) : Good ps a b p := by
    simp only [shown,List.mem_cons] at hp
    rcases hp with eq|eq|m
    · rw [eq]
      exact (g.aperture h).good_bound
    · rw [eq]
      exact gv
    exact g.good_black h p m
  apply grade_iff.mpr
  intro l hl _ r hr ge
  have low := (all l hl).1
  have high := (all r hr).2 ge
  omega

theorem Gallery.sight (g : Gallery s t C a b) (h : Corner t ps)
    (rel : run s.toState n=t.toState) : Frame.sight ps=true := by
  obtain ⟨size,gap⟩ := g.size h
  obtain ⟨x,y⟩ := g.axes h
  exact (sight_iff h rel size).mpr
    ⟨gap,x,y,Bool.and_eq_true_iff.mpr ⟨g.grade h 0,g.grade h 1⟩⟩

theorem all_frames (h : EventuallyStandard s.toState) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run s.toState n).board ps → seek ps=true := by
  obtain ⟨r,T,a,b,k⟩ := align h
  rw [←FiniteState.toState_rotate] at k
  obtain ⟨N,late⟩ := k.gallery
  refine ⟨N,?_⟩
  intro n hn ps listed
  rw [←s.toState_run] at listed
  have rel := rotate_later (s.toState_run n).symm r
  obtain ⟨C,x,y,g⟩ := late n hn _ rel
  exact seek_iff.mpr ⟨r,g.sight (listed.corner r) rel⟩

#print axioms Gallery.grade
#print axioms Gallery.sight
#print axioms all_frames
end LangtonsAnt.Pigment.Frame
