import TraceBoth

/-!
# A visible positive mark on an axial tail activates the whole signal
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

variable {s : State} {z : Box} {v : Point} {w : Nat → Bool} {U T P : Nat}

private theorem axial_side (hv : v.1=0 ∨ v.2=0) (a b : Direction)
    (ha : 0<wall (Grid.point v) a) (hb : 0<wall (Grid.point v) b) :
    a.horizontal=b.horizontal := by
  cases a <;> cases b <;>
    simp [Direction.horizontal,Grid.point,wall] at ha hb ⊢ <;> omega


private theorem moving (hv : v.1=0 ∨ v.2=0) (a : Direction)
    (ha : 0<wall (Grid.point v) a) : a.horizontal=true ↔ v.1≠0 := by
  cases a <;> simp [Direction.horizontal,Grid.point,wall] at ha ⊢ <;> omega

/-- Relative to the aligned start t, the visible offsets are exactly the
ones whose displacements use the moving axis. -/
def Moving (s : State) (v : Point) (t : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, Visible w i ↔ (arrivalX s (t+i)=true ↔ v.1≠0)

theorem axial (hh : HighwayFrom s T P v) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) (z : Box) :
    ∃ U, ∀ i≥U, ∀ j≥U, bit s z i=true → bit s z j=true →
      (side s i).horizontal=(side s j).horizontal := by
  obtain ⟨u,hu,he,_⟩ := event_schedule hh z.a z.b z.c z.d
  refine ⟨u,?_⟩
  intro i hi j hj h₁ h₂
  exact axial_side hv _ _ (forward hh hp (by omega) h₁ (he i hi))
    (forward hh hp (by omega) h₂ (he j hj))


theorem LateProjection.aligned (h : LateProjection s z w) (ho : Nonempty w)
    (hh : HighwayFrom s T P v) (hp : 0<P) (hv : v.1=0 ∨ v.2=0) :
    ∀ A, ∃ t≥A, Projection s z t w ∧ Moving s v t w := by
  obtain ⟨u,hu,eg,_⟩ := event_schedule hh z.a z.b z.c z.d
  obtain ⟨j,hj⟩ := ho
  intro A
  obtain ⟨t,ht,he⟩ := h (A+u)
  have hx (k : Nat) (hk : w k=true) : arrivalX s (t+k)=true ↔ v.1≠0 :=
    moving hv _ (forward hh hp (by omega) ((he k).mp hk).1 (eg _ (by omega)))
  refine ⟨t,by omega,he,fun i => ?_⟩
  constructor
  · rintro ⟨k,hk,hh'⟩
    have ha : arrivalX s (t+k)=arrivalX s (t+i) := (axis _ _ _ _).mpr hh'
    rw [←ha]
    exact hx k hk
  intro hi
  refine ⟨j,hj,(axis s t j i).mp ?_⟩
  exact Bool.eq_iff_iff.mpr ((hx j hj).trans hi.symm)

theorem LateProjection.axial_suffix (h : LateProjection s z w) (ho : Nonempty w)
    (hh : HighwayFrom s T P v) (hp : 0<P) (hv : v.1=0 ∨ v.2=0) :
    ∀ A, ∃ t≥A, Suffix s z t w ∧ Moving s v t w := by
  obtain ⟨U,hu⟩ := axial hh hp hv z
  obtain ⟨j,hj⟩ := ho
  intro A
  obtain ⟨t,ht,he,hv'⟩ := h.aligned ⟨j,hj⟩ hh hp hv (A+U)
  have hm := ((he j).mp hj).1
  refine ⟨t,by omega,?_,hv'⟩
  intro i
  rw [Bool.eq_iff_iff,he i]
  constructor
  · intro hi
    have hs := hu _ (by omega) _ (by omega) hm hi
    exact ⟨hi,j,hj,(axis s t j i).mp hs⟩
  exact And.left

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.axial
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.LateProjection.aligned
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.LateProjection.axial_suffix
