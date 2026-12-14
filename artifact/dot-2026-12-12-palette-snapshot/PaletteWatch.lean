import PaletteRadius

/-!
# A current-snapshot flag

Only the current head location and list of black cells are inspected.
The test makes four passes over rotated copies; all operations within
one copy are linear scans. A positive result is sound if the current
radius is at least twice that of an earlier state on the orbit.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0

def room (t : FiniteState) : Int := ↑(radius t / 2)
def cut (t : FiniteState) : Int := tip t-17
def floorScore (t : FiniteState) : Int := lowest (cut t) (cut t-6-room t) (points t)

def signal (t : FiniteState) : Bool :=
  decide (room t<cut t-5) &&
    (points t).all fun p => decide (p.1<cut t ∨ upper (cut t) p<floorScore t+14)

def watch (t : FiniteState) : Bool :=
  [Direction.north,.east,.south,.west].any fun r => signal (t.rotate r)

theorem watch_iff {t : FiniteState} : watch t=true ↔ ∃ r, signal (t.rotate r)=true := by
  unfold watch
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,_,h⟩;exact ⟨r,h⟩
  rintro ⟨r,h⟩
  exact ⟨r,by cases r <;> simp,h⟩

theorem direction_free (t : FiniteState) (d : Direction) :
    watch {t with dir:=d}=watch t := rfl

theorem lowest_iff {X a c : Int} {ps : List Point} :
    c≤lowest X a ps ↔ c≤a ∧ ∀ p∈ps, p.1≤X+11 → c≤lower X p := by
  induction ps with
  | nil => simp [lowest]
  | cons p l ih =>
    by_cases h : p.1≤X+11
    · have le_min (u v : Int) : c≤min u v ↔ c≤u ∧ c≤v := by omega
      simp [lowest,h,le_min,ih,and_left_comm]
    simp [lowest,h,ih]

private theorem left_support {s t : FiniteState} (large : 2*radius s≤radius t)
    (q : Point) (e : q∈points s) :
    q.1≤room t ∧ -room t≤q.2 := by
  have h := norm_le e
  unfold norm at h
  unfold room
  omega

theorem signal_test {s t : FiniteState} (large : 2*radius s≤radius t)
    (h : signal t=true) : test (cut t) s t=true := by
  unfold signal at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hsmall := h.1
  have hfloor := (lowest_iff (X:=cut t) (a:=cut t-6-room t) (ps:=points t)
    (c:=floorScore t)).mp (Int.le_refl _)
  have start : s.pos.1<cut t-5 := by
    have a := (left_support large s.pos (by simp [points])).1
    omega
  unfold test
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true]
  refine ⟨⟨⟨start,?_⟩,?_⟩,(scan_exact (show s.toState.pos.1≤cut t+11 from by
    change s.pos.1≤_;omega)).mpr ?_⟩
  · intro p hp
    have a := (left_support large p (List.mem_cons_of_mem _ hp)).1
    omega
  · obtain ⟨p,hp,he⟩ := tip_attained t
    unfold cut
    rcases List.mem_cons.mp hp with a|a
    · left;subst p;omega
    exact Or.inr ⟨p,a,by omega⟩
  · have split (p : Point) (hp : p∈snap s.toState t.toState (s.black++t.black)) :
        p∈points s ∨ p∈points t := by
      simp only [snap,FiniteState.toState,List.mem_cons,List.mem_append] at hp
      simp only [points,List.mem_cons]
      rcases hp with e|e|e|e
      · exact Or.inl (Or.inl e)
      · exact Or.inr (Or.inl e)
      · exact Or.inl (Or.inr e)
      exact Or.inr (Or.inr e)
    intro l hl le r hr re
    have u : upper (cut t) r<floorScore t+14 := by
      rcases split _ hr with old|new
      · have x := left_support large r old
        omega
      have k := h.2 r new
      omega
    rcases split _ hl with old|new
    · have x := left_support large l old
      unfold lower
      omega
    have down := hfloor.2 l new le
    omega

theorem watch_sound (rule : RouteRule) {s t : FiniteState}
    (later : ∃ n, run s.toState n=t.toState)
    (large : 2*radius s≤radius t) (h : watch t=true) :
    EventuallyStandard s.toState := by
  obtain ⟨r,hr⟩ := watch_iff.mp h
  obtain ⟨n,hn⟩ := later
  have rel : run (s.rotate r).toState n=(t.rotate r).toState := by
    rw [FiniteState.toState_rotate,FiniteState.toState_rotate,rotate_run,hn]
  have size : 2*radius (s.rotate r)≤radius (t.rotate r) := by
    rw [radius_rotate,radius_rotate];exact large
  have good := from_test rule ⟨n,rel⟩ (signal_test size hr)
  rw [FiniteState.toState_rotate] at good
  obtain ⟨T,v,hv,hh⟩ := good
  have back := hh.rotate (inverseRotation r)
  have inv : rotateState (inverseRotation r) (rotateState r s.toState)=s.toState := by
    cases r <;> cases s with
    | mk b p d => cases d <;> simp [rotateState,rotatePoint,inverseRotation,FiniteState.toState,
        rotateDir,Direction.left,Direction.right]
  rw [inv] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

#print axioms direction_free
#print axioms signal_test
#print axioms watch_sound
end LangtonsAnt.Palette
