import SnowClearLeaf
import SnowTwinFamily

namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
open Survey

theorem strict {s : State} {N : Nat} (hv : reach s N=N) (hn : 39≤N) :
    5*white s N<3*N+10 := by
  apply Nat.lt_of_not_ge
  intro he
  have ht : 7*N+20≤One.score s N := by unfold One.score;omega
  have := cutoff checked35 hv ht (by omega)
  omega

theorem strict_marks {N : Nat} (f : FiniteState) (hv : reach f.toState N=N)
    (hn : 39≤N) : 2*N<5*f.black.length+10 :=
  marks checked35 f hv hn

/-- Equality also fails at 36,37,38, since equality requires 5∣N. -/
theorem above35 {s : State} {N : Nat} (hv : reach s N=N) (hn : 35<N) :
    5*white s N≤3*N+9 := by
  by_cases hh : 39≤N
  · exact Nat.le_of_lt_succ (strict hv hh)
  have := Square.simple hv
  omega

theorem last_contact {s : State} {N : Nat} (hv : reach s N=N)
    (he : 5*white s N=3*N+10) : N≤35 := by
  by_cases hn : 35<N
  · have := above35 hv hn
    omega
  omega

theorem excludes40 (f : FiniteState) (hb : f.black.length=14) :
    reach f.toState 40≠40 := by
  intro he
  have := strict_marks f he (by decide)
  omega

theorem fourteen {N : Nat} :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=14 ∧ reach f.toState N=N)
      ↔ N≤39 := by
  constructor
  · rintro ⟨f,_,hb,hv⟩
    by_cases hn : 39≤N
    · have := strict_marks f hv hn
      omega
    omega
  · intro hn
    obtain ⟨f,hd,hb,_,_,hv,_⟩ :=
      Spiral.Twin.realized (B:=14) (D:=11) (by decide)
    change reach f.toState 39=39 at hv
    have hg := (gap f.toState N (39-N)).2
    rw [Nat.add_sub_of_le hn] at hg
    have := size f.toState N
    exact ⟨f,hd,hb,by omega⟩

#print axioms strict
#print axioms strict_marks
#print axioms above35
#print axioms last_contact
#print axioms excludes40
#print axioms fourteen
end LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
