import DiagonalStripPeriodicity
import PeriodicWord

namespace LangtonsAnt.DiagonalStrip

/-- The strip may be parallel to either lattice diagonal. -/
def EventuallyInDiagonalStrip (s : State) : Prop :=
  ∃ r : Direction, ∃ B : Int, ∃ W T : Nat, ∀ n, T ≤ n →
    B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+W

def HasDiagonalTail (s : State) : Prop := ∃ r : Direction, TranslatingTail (rotateState r s)

theorem oriented_strip_iff_diagonal_tail (s : State) (hf : FiniteSupport s.board) :
    EventuallyInDiagonalStrip s ↔ HasDiagonalTail s := by
  constructor
  · rintro ⟨r,B,W,T,h⟩
    exact ⟨r, eventual_strip_translating_tail _ B W T (finiteSupport_rotate hf r) h⟩
  · rintro ⟨r,h⟩
    obtain ⟨B,W,T,h'⟩ := translating_tail_eventually_strip h
    exact ⟨r,B,W,T,h'⟩

theorem diagonal_tail_has_consistent_word {s : State} (hf : FiniteSupport s.board)
    (h : HasDiagonalTail s) :
    ∃ r : Direction, ∃ T P : Nat, ∃ m : Int,
      0 < P ∧ m ≠ 0 ∧ HighwayFrom (rotateState r s) T P (m,-m) ∧
      ConsistentWord P (fun i => readColor (rotateState r s) (T+i)) := by
  obtain ⟨r,T,P,m,hP,hm,hh,_⟩ := h
  exact ⟨r,T,P,m,hP,hm,hh,periodic_tail_consistent_at_start (finiteSupport_rotate hf r) hP hh⟩

theorem diagonal_drift_normalize {v : Point} (h : DiagonalDrift v) :
    ∃ r : Direction, ∃ m : Int, m ≠ 0 ∧ rotatePoint r v = (m,-m) := by
  obtain ⟨x,y⟩ := v
  rcases h with ⟨hx,hy⟩
  change x = 2 ∨ x = -2 at hx
  change y = 2 ∨ y = -2 at hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨.east, 2, by decide, by change (y,-x) = _; simp [hx,hy]⟩
  · exact ⟨.north, 2, by decide, by change (x,y) = _; simp [hx,hy]⟩
  · exact ⟨.north, -2, by decide, by change (x,y) = _; simp [hx,hy]⟩
  · exact ⟨.east, -2, by decide, by change (y,-x) = _; simp [hx,hy]⟩

theorem standard_has_diagonal_tail {s : State} {T : Nat} {v : Point}
    (hd : DiagonalDrift v) (h : StandardHighwayFrom s T v) : HasDiagonalTail s := by
  obtain ⟨r,m,hm,he⟩ := diagonal_drift_normalize hd
  have hh := h.1.rotate r
  rw [he] at hh
  refine ⟨r,T,104,m,by decide,hm,hh,?_⟩
  intro j
  rw [rotate_readColor, rotate_readColor, show T+j+104=T+(j+104) by omega,
    h.2 (j+104), h.2 j]
  simp only [standardColor, Nat.add_mod_right]

def AllFiniteEventuallyInDiagonalStrip : Prop :=
  ∀ s : State, FiniteSupport s.board → EventuallyInDiagonalStrip s

def DiagonalTailsAreStandard : Prop :=
  ∀ s : State, FiniteSupport s.board → HasDiagonalTail s →
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v

/-- Two separate obligations remain: global strip capture, and classification
of diagonal translating tails. There is no hypothesis about oblique words. -/
theorem highway_iff_strip_capture_and_diagonal_classification :
    HighwayConjecture ↔ AllFiniteEventuallyInDiagonalStrip ∧ DiagonalTailsAreStandard := by
  constructor
  · intro h
    refine ⟨fun s hf => ?_, fun s hf _ => h s hf⟩
    obtain ⟨T,v,hv,hh⟩ := h s hf
    exact (oriented_strip_iff_diagonal_tail s hf).2 (standard_has_diagonal_tail hv hh)
  · intro h s hf
    exact h.2 s hf ((oriented_strip_iff_diagonal_tail s hf).1 (h.1 s hf))

#print axioms diagonal_tail_has_consistent_word
#print axioms highway_iff_strip_capture_and_diagonal_classification
end LangtonsAnt.DiagonalStrip
