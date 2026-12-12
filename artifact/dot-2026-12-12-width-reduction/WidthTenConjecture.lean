import TenRosterSound
import PassageUpperSpeed
import TwoCellDiagonalExtremal

namespace LangtonsAnt.WidthTen

open FinitePassage

def OrientedWidthTen (s : State) : Prop :=
  ∃ r : Direction, ∃ B : Int, ∃ T : Nat, ∀ n, T ≤ n →
    B ≤ weight (run (rotateState r s) n).pos ∧
      weight (run (rotateState r s) n).pos ≤ B+10

private theorem standard_trace_span (n : Nat) :
    -1 ≤ weight (wordPos TwoCellDiagonal.stdHighwaySE n) ∧
      weight (wordPos TwoCellDiagonal.stdHighwaySE n) ≤ 9 := by
  let w := TwoCellDiagonal.stdHighwaySE
  have hc : ConsistentWord 104 w := TwoCellDiagonal.stdHighwaySE_consistent
  have hw (i : Nat) : w (i % 104) = w i := by
    unfold w TwoCellDiagonal.stdHighwaySE repeatWord certifiedColor
    simp only [Nat.add_mod, Nat.mod_mod]
  have he : repeatWord 104 w = w := funext hw
  change -1 ≤ weight (wordPos w n) ∧ weight (wordPos w n) ≤ 9
  have hg := repeatWord_position hc.1 n
  rw [he, TwoCellDiagonal.stdHighwaySE_drift] at hg
  rw [hg]
  have hi : n%104 < 104 := Nat.mod_lt _ (by decide)
  have hlo := botLayer_le_layer (w := w) hi
  have hhi := layer_le_topLayer (w := w) hi
  rw [TwoCellDiagonal.stdHighwaySE_botLayer] at hlo
  rw [TwoCellDiagonal.stdHighwaySE_topLayer] at hhi
  simp only [layer,weight,addPoint,scalePoint] at hlo hhi ⊢
  omega

/-- Every standard tail, not just one exemplar, has an eventual strip of
width ten. Align the read word at its canonical phase-seven heading. -/
theorem standard_captured_ten {s : State} (hs : EventuallyStandard s) : OrientedWidthTen s := by
  obtain ⟨T,v,_,hh⟩ := hs
  let t := run s (T+7)
  let r := inverseRotation t.dir
  let u := normalize t.dir t.pos t
  let c := weight (rotatePoint r (negPoint t.pos))
  have h0 : u.pos = (0,0) := by
    change rotatePoint r (addPoint (negPoint t.pos) t.pos) = (0,0)
    have hz : addPoint (negPoint t.pos) t.pos = (0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    rw [hz,rotatePoint_zero]
  have hd : u.dir = .north := by
    change rotateDir (inverseRotation t.dir) t.dir = .north
    simpa only [rotateDir_north] using rotateDir_inverse t.dir .north
  have hr : readColor u = TwoCellDiagonal.stdHighwaySE := by
    funext n
    rw [show readColor u n = readColor t n from normalize_readColor _ _ _ _]
    have he := hh.2 (7+n)
    simp only [standardColor_eq_certifiedColor] at he
    change readColor (run s (T+7)) n = _
    unfold readColor at he ⊢
    rw [← run_add,Nat.add_assoc]
    simpa [TwoCellDiagonal.stdHighwaySE,repeatWord,certifiedColor,Nat.add_comm] using he
  refine ⟨r,-1-c,T+7,?_⟩
  intro n hn
  let j := n-(T+7)
  have he : wordPos TwoCellDiagonal.stdHighwaySE j = (run u j).pos := by
    rw [← hr]
    exact wordPos_reads h0 hd j
  have hspan := standard_trace_span j
  rw [he, show u = normalize t.dir t.pos t by rfl, normalize_run] at hspan
  have hk : run t j = run s n := by
    change run (run s (T+7)) j = _
    rw [← run_add,show T+7+j = n by dsimp [j]; omega]
  rw [hk] at hspan
  change -1 ≤ weight (rotatePoint r (addPoint (negPoint t.pos) (run s n).pos)) ∧
    weight (rotatePoint r (addPoint (negPoint t.pos) (run s n).pos)) ≤ 9 at hspan
  simp only [rotatePoint_add,weight_addPoint] at hspan
  change -1 ≤ c + weight (rotatePoint r (run s n).pos) ∧
    c + weight (rotatePoint r (run s n).pos) ≤ 9 at hspan
  rw [rotate_run]
  change -1-c ≤ weight (rotatePoint r (run s n).pos) ∧
    weight (rotatePoint r (run s n).pos) ≤ -1-c+10
  omega

theorem captured_ten_standard_of_roster {D : Row → Prop} (hD : Roster D) {s : State}
    (hf : FiniteSupport s.board) (hs : OrientedWidthTen s) : EventuallyStandard s := by
  obtain ⟨r,B,T,h⟩ := hs
  obtain ⟨U,v,hv,hh⟩ := eventual_standard_of_roster hD (finiteSupport_rotate hf r) B T h
  have h' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  refine ⟨U,_,?_,h'⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

/-- Conditional on a complete frontier certificate, the global problem is
equivalent to two geometric/dynamical questions with no read-word tests:
positive upper speed for all initial boards, and width-ten confinement of
every translating periodic tail. Neither of these obligations is asserted. -/
theorem highway_iff_speed_and_width_of_roster {D : Row → Prop} (hD : Roster D) :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → PositiveUpperSpeed s) ∧
      (∀ s : State, FiniteSupport s.board → PeriodicTail s → OrientedWidthTen s) := by
  constructor
  · intro h
    refine ⟨fun s hf => ?_,fun s hf _ => standard_captured_ten (h s hf)⟩
    obtain ⟨T,v,_,hh⟩ := h s hf
    exact periodic_positive ⟨T,104,v,by decide,hh.1⟩
  · rintro ⟨h₁,h₂⟩ s hf
    exact captured_ten_standard_of_roster hD hf
      (h₂ s hf ((positive_iff_periodic hf).1 (h₁ s hf)))

#print axioms standard_captured_ten
#print axioms captured_ten_standard_of_roster
#print axioms highway_iff_speed_and_width_of_roster

end LangtonsAnt.WidthTen
