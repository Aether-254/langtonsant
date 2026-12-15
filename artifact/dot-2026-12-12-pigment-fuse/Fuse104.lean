import FuseExtremal
import Period104Verified
import DelayedHighway

/-!
# Sharp minimum initial ink for translation from step zero

The external period-104 classification is used only in this adapter.
The time-zero hypothesis matters: arbitrary transients are not covered
by a lower bound on the initial number of cells.
-/
namespace LangtonsAnt.Pigment.Fuse
open Period104Certified
set_option maxHeartbeats 0
variable {s : State} {f : FiniteState} {v : Point} {ps : List Point}

theorem periodic_iff (hf : FiniteSupport s.board) :
    Periodic s ↔ ∃ i, Signal s i := by
  constructor
  · intro h
    exact immediate h ((standard_iff_periodic_reads hf).mpr ⟨0,fun k _ => h k⟩)
  rintro ⟨i,h⟩
  exact h.periodic

theorem translation_iff (f : FiniteState) :
    (∃ v, HighwayFrom f.toState 0 104 v) ↔ Periodic f.toState := by
  constructor
  · rintro ⟨v,h⟩ k
    exact h.reads_periodic (Nat.zero_le _)
  intro k
  obtain ⟨i,h⟩ := (periodic_iff f.finiteSupport).mp k
  obtain ⟨v,_,t⟩ := h.highway
  exact ⟨v,t⟩

theorem periodic_eleven (h : Periodic f.toState) : 11≤f.black.length := by
  obtain ⟨_,a⟩ := (periodic_iff f.finiteSupport).mp h
  exact a.eleven

theorem translation_eleven (h : HighwayFrom f.toState 0 104 v) : 11≤f.black.length :=
  periodic_eleven ((translation_iff f).mp ⟨v,h⟩)

theorem periodic_cases (cap : f.black.length≤11) :
    Periodic f.toState ↔ First f.toState ∨ Second f.toState :=
  (periodic_iff f.finiteSupport).trans (cyclic_iff cap)

theorem translation_cases (cap : f.black.length≤11) :
    (∃ v, HighwayFrom f.toState 0 104 v) ↔ First f.toState ∨ Second f.toState :=
  (translation_iff f).trans (periodic_cases cap)

private theorem realize (covers : ∀ p, s.board p=true → p∈ps) :
    ∃ g : FiniteState, g.toState=s ∧ g.black.length≤ps.length := by
  let g : FiniteState := ⟨ps.filter s.board,s.pos,s.dir⟩
  have e : g.toState.board=s.board := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [g,FiniteState.toState,decide_eq_true_eq,List.mem_filter]
    exact and_iff_right_of_imp (covers p)
  exact ⟨g,by change State.mk g.toState.board s.pos s.dir=s;rw [e],
    List.length_filter_le _ _⟩

theorem cover (h : HighwayFrom s 0 104 v) (covers : ∀ p, s.board p=true → p∈ps) :
    11≤ps.length ∧ (ps.length≤11 → First s ∨ Second s) := by
  obtain ⟨g,e,k⟩ := realize covers
  rw [←e] at h ⊢
  exact ⟨Nat.le_trans (translation_eleven h) k,
    fun l => (translation_cases (Nat.le_trans k l)).mp ⟨v,h⟩⟩

#print axioms periodic_iff
#print axioms translation_iff
#print axioms periodic_eleven
#print axioms translation_eleven
#print axioms periodic_cases
#print axioms translation_cases
#print axioms cover
end LangtonsAnt.Pigment.Fuse
