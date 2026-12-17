import TraceMixed

/-!
# Every nonzero drift component generates arbitrarily late records
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

variable {s : State} {p : Box} {v : Point} {w : Nat → Bool} {T A P : Nat}

theorem advancing (hh : HighwayFrom s T P v) (hv : v.1≠0)
    (a b : Int) (L : Nat) : ∃ i≥L, newColumn s a b i=true := by
  obtain ⟨u,_,h⟩ := width_transport hh a b
  apply Classical.byContradiction
  intro hn
  have he (k : Nat) : width s a b (L+u+k)=width s a b (L+u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hx : newColumn s a b (L+u+k)≠true := fun g => hn ⟨_,by omega,g⟩
      rw [←Nat.add_assoc,width_step,ite_eq_right hx,ih,Nat.add_zero]
  have ht := h (L+u) (by omega)
  rw [he P] at ht
  omega

theorem Suffix.both (h : Suffix s p A w) (hh : HighwayFrom s T P v)
    (hx : v.1≠0) (hy : v.2≠0) : Mixed w := by
  obtain ⟨x,hx',he⟩ := advancing hh hx p.a p.b A
  obtain ⟨y,hy',hg⟩ := advancing (hh.rotate .east) hy p.c p.d A
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy'
  rw [(record_axes s p.a p.b p.c p.d _).1,Bool.and_eq_true] at he
  rw [(record_axes s p.a p.b p.c p.d _).2,Bool.and_eq_true] at hg
  refine mixed_of_pair ((h i).symm.trans he.1) ((h j).symm.trans hg.1) ?_
  intro hpar
  have ea : arrivalX s (A+i)=arrivalX s (A+j) := (axis _ _ _ _).mpr hpar
  have hv := hg.2
  rw [←ea,he.2] at hv
  contradiction

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.advancing
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Suffix.both
