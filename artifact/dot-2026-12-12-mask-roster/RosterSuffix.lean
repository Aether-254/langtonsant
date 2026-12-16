import PanelSolve

/-!
# Late read and physical spectra survive an aligned suffix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def Aligned (s t : State) (U : Nat) := ∀ n, readColor s (U+n)=readColor t n

/-- Least eventual physical period. Competing translations may start
anywhere, and need not have the same displacement. -/
def Minimal (s : State) (P : Nat) :=
  0<P ∧ Travel s P ∧ ∀ R, 0<R → Travel s R → P≤R

variable {s t : State} {U R P Q : Nat}

theorem Minimal.unique (h : Minimal s P) (h' : Minimal s Q) : P=Q :=
  Nat.le_antisymm (h.2.2 Q h'.1 h'.2.1) (h'.2.2 P h.1 h.2.1)

theorem minimal (h : LeastReadPeriod P (readColor s)) : Minimal s P := by
  refine ⟨h.1,(root_spectrum h P).2.1.mpr (Nat.dvd_refl _),fun R hr hh => ?_⟩
  exact Nat.le_of_dvd hr ((root_spectrum h R).2.1.mp hh)

theorem Aligned.echo (h : Aligned s t U) (R : Nat) : Echo s R ↔ Echo t R := by
  constructor
  · rintro ⟨T,hT⟩
    exact ⟨T,fun n hn => by rw [←h,←h,←Nat.add_assoc,hT _ (by omega)]⟩
  rintro ⟨T,hT⟩
  refine ⟨U+T,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show U≤n by omega)
  rw [Nat.add_assoc,h,h,hT i (by omega)]

theorem Aligned.travel (h : Aligned s t U) (R : Nat) : Travel s R ↔ Travel t R := by
  rw [←echo_iff,←echo_iff,h.echo]

theorem Aligned.minimal (h : Aligned s t U) (P : Nat) : Minimal s P ↔ Minimal t P := by
  simp only [Minimal,h.travel]

theorem Aligned.start (h : Aligned s t U) (hp : ReadPeriod P (readColor t)) :
    HighwayFrom s U P (vector s U P) := by
  have he : ∀ n≥U, readColor s (n+P)=readColor s n := by
    intro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_assoc,h,h,hp i]
  obtain ⟨w,hw⟩ := highwayFrom_iff_reads.mpr he
  have hv : vector s U P=w := by
    rw [vector,(hw U (Nat.le_refl _)).1]
    apply Prod.ext <;> simp only [subPoint] <;> omega
  rwa [hv]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Minimal.unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.minimal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Aligned.echo
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Aligned.travel
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Aligned.minimal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Aligned.start
