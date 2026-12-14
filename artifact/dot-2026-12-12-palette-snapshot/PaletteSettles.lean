import PaletteWatch

/-!
# Acceptance on an eastern diagonal tail

It suffices that the head escapes east while its weight eventually
stays in any fourteen consecutive integer levels. Nothing is assumed
about the old black cells. Their finitely many positions and the
entire transient are absorbed by the growing radius.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0
variable {s t : FiniteState} {C T n : Nat} {B : Int}

def Coastal (B : Int) (p : Point) : Prop :=
  0≤p.1 ∧ B≤weight p ∧ weight p≤B+13

theorem signal_of_footprint
    (area : ∀ p∈points t, norm p≤C ∨ Coastal B p)
    (far : 4*((C:Int)+B.natAbs+30)≤tip t) :
    signal t=true := by
  have lim : (radius t : Int)≤tip t+B.natAbs+13 := by
    have w : radius t ∈ (points t).map norm := List.max_mem _
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp w
    have x := tip_le hp
    have e := area p hp
    unfold Coastal weight norm at e
    unfold norm at eq
    omega
  have gap : room t<cut t-5 ∧ B≤cut t-6-room t := by
    unfold cut room
    omega
  have hi : B≤floorScore t := by
    apply lowest_iff.mpr
    refine ⟨gap.2,?_⟩
    intro p hp _
    have e := area p hp
    unfold Coastal weight norm at e
    unfold lower cut
    omega
  unfold signal
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨gap.1,?_⟩
  intro p hp
  have e := area p hp
  unfold Coastal weight norm at e
  unfold upper cut
  omega

private theorem cover_old (ps : List Point) : ∃ C : Nat, ∀ p∈ps, norm p≤C := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons a ps ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨max C (norm a),?_⟩
    intro p he
    rcases List.mem_cons.mp he with eq|old
    · subst p;omega
    have e := h p old
    omega

/-- One fixed bound works for every later snapshot, even if some
transient cells are subsequently revisited. -/
theorem footprint
    (band : ∀ i≥T, Coastal B (run s.toState i).pos) :
    ∃ C : Nat, ∀ n≥T, ∀ t : FiniteState, run s.toState n=t.toState →
      ∀ p∈points t, norm p≤C ∨ Coastal B p := by
  let early := (List.range T).map fun i => (run s.toState i).pos
  obtain ⟨K,old⟩ := cover_old (s.black++early)
  refine ⟨K,?_⟩
  intro n hn t ht p hp
  rcases List.mem_cons.mp hp with eq|black
  · right
    have h := band n hn
    rw [ht] at h
    rw [eq];exact h
  by_cases touched : ∃ i<n, (run s.toState i).pos=p
  · obtain ⟨i,_,he⟩ := touched
    by_cases before : i<T
    · left
      exact old p (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨i,List.mem_range.mpr before,he⟩)))
    rw [←he]
    exact Or.inr (band i (by omega))
  have e := TraceHull.untouched s.toState n p (fun i hi hit => touched ⟨i,hi,hit⟩)
  rw [ht] at e
  have present : p∈s.black := by simpa [FiniteState.toState,black] using e.symm
  exact Or.inl (old p (List.mem_append.mpr (Or.inl present)))

theorem signal_late (s : FiniteState)
    (band : ∀ i≥T, B≤weight (run s.toState i).pos ∧ weight (run s.toState i).pos≤B+13)
    (east : ∀ x : Int, ∃ N, ∀ i≥N, x<(run s.toState i).pos.1) :
    ∃ D, ∀ n≥D, ∀ t : FiniteState, run s.toState n=t.toState → signal t=true := by
  obtain ⟨A,hA⟩ := east 0
  have coast : ∀ i≥T+A, Coastal B (run s.toState i).pos :=
    fun i h => ⟨Int.le_of_lt (hA i (by omega)),band i (by omega)⟩
  obtain ⟨K,hK⟩ := footprint coast
  obtain ⟨C,hC⟩ := east (4*((K:Int)+B.natAbs+30))
  refine ⟨T+A+C,?_⟩
  intro n hn t rel
  apply signal_of_footprint (hK n (by omega) t rel)
  have g := hC n (by omega)
  rw [rel] at g
  change 4*((K:Int)+B.natAbs+30)<t.pos.1 at g
  exact Int.le_trans (Int.le_of_lt g) (tip_le (s:=t) (p:=t.pos) (by simp [points]))

#print axioms signal_of_footprint
#print axioms footprint
#print axioms signal_late
end LangtonsAnt.Palette
