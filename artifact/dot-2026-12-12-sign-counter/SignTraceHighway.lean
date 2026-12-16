import SignTraceHamming
import ReadTail

/-!
# Eventual affine Hamming growth and physical translation

For finite-support initial boards the affine step periods of
the scalar Hamming signal are exactly the translation periods.
A positive period forces growth at least eight per period, even
if the affine equation starts before the translating suffix.
-/

namespace LangtonsAnt.SignTrace

variable {s : State} {R : Board} {P T : Nat} {d : Int} {v : Point}

theorem translates (h : FiniteSupport R) :
    Eventual (signal R s) P ↔ ∃ U v, HighwayFrom s U P v := by
  rw [finite h]
  exact exists_congr fun _ => highwayFrom_iff_reads.symm

theorem affine_translation (hf : FiniteSupport s.board) :
    (∃ T d, Affine s T P d) ↔ ∃ U v, HighwayFrom s U P v := by
  rw [finite_reference hf]
  exact exists_congr fun _ => highwayFrom_iff_reads.symm

theorem sync (hf : FiniteSupport s.board) (hp : 0<P) (h : Affine s T P d) :
    ∃ U v, T≤U ∧ HighwayFrom s U P v ∧
      (∀ i, U≤i → signal s.board s i=readColor s i) ∧
      d=wordGrowthInt P (fun j => readColor s (U+j)) := by
  obtain ⟨X,hx⟩ := hf
  have hh : Apart s.board plain X false := by
    intro p hp
    cases he : s.board p
    · rfl
    exact (hp (hx _ he)).elim
  obtain ⟨U,hu,he,hr⟩ := transfer hh (affine_iff.mp ⟨d,h⟩) hp
  simp only [reads,Bool.xor_false] at he hr
  obtain ⟨w,hw⟩ := highwayFrom_iff_reads.mpr hr
  refine ⟨U,w,hu,hw,he,?_⟩
  rw [←h U hu,sum]
  exact congrArg (wordGrowthInt P) (funext fun j => he _ (by omega))

theorem growth (hf : FiniteSupport s.board) (hp : 0<P) (h : Affine s T P d) : 8≤d := by
  obtain ⟨_,_,_,hw,_,hd⟩ := sync hf hp h
  rw [hd]
  exact BlackCountBound.finite_highway_growthInt_ge_eight hf hp hw

theorem no_periodic_size (hf : FiniteSupport s.board) (hp : 0<P) :
    ¬ Affine s T P 0 := by
  intro h
  have := growth hf hp h
  omega

theorem diagonal (hf : FiniteSupport s.board)
    (h : HighwayFrom s T 104 v) (hd : DiagonalDrift v) :
    (∃ U d, Affine s U P d) ↔ 104∣P := by
  rw [finite_reference hf]
  exact h.read_period_of_diagonal104 hd

end LangtonsAnt.SignTrace
