import ReturnSearch
import ReadTail

/-!
# All late periods of an immediate translating seed
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord Span

def Echo (s : State) (R : Nat) := ∃ T, ∀ n≥T, readColor s (n+R)=readColor s n

def Travel (s : State) (R : Nat) := ∃ T w, HighwayFrom s T R w

variable {s : State} {P R Q T : Nat} {w : Point}

theorem echo_iff : Echo s R ↔ Travel s R := by
  unfold Echo Travel
  exact exists_congr fun _ => highwayFrom_iff_reads.symm

theorem Echo.now (hp : 0<P) (hh : ReadPeriod P (readColor s)) (h : Echo s R) :
    ReadPeriod R (readColor s) := by
  obtain ⟨_,ht⟩ := h
  exact RootTail.period_of_eventual_period hp hh ht

theorem even_of_translation (h : HighwayFrom s T R w) : R%2=0 := by
  have he : arrivalX s (T+R)=arrivalX s T := by
    unfold arrivalX
    rw [Nat.add_right_comm T R 1,(h (T+1) (by omega)).2]
  rw [arrival_shift] at he
  by_cases hn : R%2=0
  · exact hn
  rw [ite_eq_right hn] at he
  cases hx : arrivalX s T <;> rw [hx] at he <;> contradiction

theorem Echo.even (h : Echo s R) : R%2=0 := by
  obtain ⟨_,_,hh⟩ := echo_iff.mp h
  exact even_of_translation hh

theorem root_spectrum (h : LeastReadPeriod Q (readColor s)) (r : Nat) :
    (Echo s r ↔ Q∣r) ∧ (Travel s r ↔ Q∣r) ∧
    ((∃ v, HighwayFrom s 0 r v) ↔ Q∣r) := by
  have he : Echo s r ↔ Q∣r :=
    ⟨fun he => h.dvd (he.now h.1 h.2.1),fun hd => ⟨0,fun n _ => h.2.1.of_dvd hd n⟩⟩
  refine ⟨he,echo_iff.symm.trans he,fun ⟨v,hv⟩ => he.mp (echo_iff.mpr ⟨0,v,hv⟩),?_⟩
  exact fun hd => highwayFrom_iff_reads.mpr (fun n _ => h.2.1.of_dvd hd n)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.echo_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Echo.now
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.even_of_translation
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Echo.even
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_spectrum
