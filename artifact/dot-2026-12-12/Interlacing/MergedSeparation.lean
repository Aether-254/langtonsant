import PersistA.MergedScan

/-!
# Strict interlacing and white terminal sites are not sufficient

This is a *candidate*, not a consistent word. It has two different legal
blocks, heading restoration and the correct half and full displacements.
Both strict interlacing predicates hold, and both have a genuine change of
demand. All terminal merged sites are white. Nevertheless two adjacent
occupied sites violate the cross-block transition, precluding consistency.

This separates the necessary predicate `RealInterlacing.StrictInterlacing`
from the exact test; it does not purport to separate the full shared-
boundary equations (which are already sufficient).
-/

namespace LangtonsAnt.PersistA.MergedInterlacing.Separation

open SharedBoundary GateRebase RealInterlacing

def candidate (i : Nat) : Bool :=
  "RRLRRLRRLRRLLRRRLRLRRLRRLRLRRLLR".toList[i]?.getD 'R' == 'L'

def u := U candidate 14
def v := Northwest.V candidate 32 14
def a := firstBoard u
def b := firstBoard v

theorem geometry :
    (wordTrace candidate 14).2 = .north ∧ wordPos candidate 14 = (-1,1) ∧
    (wordTrace candidate 32).2 = .north ∧ wordDrift 32 candidate = (-2,2) := by
  decide +kernel

theorem legal : u.Legal a ∧ v.Legal b := by
  exact ⟨(checkReads_iff u).mp (by decide +kernel),
    (checkReads_iff v).mp (by decide +kernel)⟩

/-- Finite reduction testing every ordered pair of supported endpoints.
The odd physical witness is then recovered by the general parity theorem. -/
theorem strict_of_pairs (s t : Block) (init : Board)
    (h : ∀ i j : Fin s.length,
      SameLayerLaneBefore (s.pos i) (s.pos j) →
      demand s init (s.pos i) ≠ demand s init (s.pos j) →
      openVisits t (s.pos i) (s.pos j) % 2 = 1) :
    StrictInterlacing s t init := by
  rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hbefore hne
  have hodd := h ⟨i,hi⟩ ⟨j,hj⟩ hbefore hne
  exact ⟨hodd, odd_openVisits_has_odd_support t hbefore hodd⟩

set_option maxRecDepth 8192 in
theorem strict_both : StrictInterlacing u v a ∧ StrictInterlacing v u b := by
  constructor
  · apply strict_of_pairs
    unfold SameLayerLaneBefore
    decide +kernel
  · apply strict_of_pairs
    unfold SameLayerLaneBefore
    decide +kernel

theorem switches :
    u.Support (1,-3) ∧ u.Support (-1,-1) ∧ SameLayerLaneBefore (1,-3) (-1,-1) ∧
    demand u a (1,-3) ≠ demand u a (-1,-1) ∧
    v.Support (2,-2) ∧ v.Support (0,0) ∧ SameLayerLaneBefore (2,-2) (0,0) ∧
    demand v b (2,-2) ≠ demand v b (0,0) := by
  simp only [Block.support_iff, SameLayerLaneBefore]
  decide +kernel

/-- In fact every black first read has an occupied site one step ahead. -/
theorem black_has_forward :
    ∀ x, 0 < mult (both u v) x → entry (both a b) x = true →
      0 < mult (both u v) (forward x) := by
  rintro ⟨side,p⟩ hp
  cases side with
  | false =>
    have h : ∀ i : Fin u.length, a (u.pos i) = true →
        0 < v.N (Northwest.advance (u.pos i) 1) := by decide +kernel
    obtain ⟨i,hi,rfl⟩ := (u.support_iff p).mpr hp
    exact h ⟨i,hi⟩
  | true =>
    have h : ∀ i : Fin v.length, b (v.pos i) = true →
        0 < u.N (Northwest.advance (v.pos i) 1) := by decide +kernel
    obtain ⟨i,hi,rfl⟩ := (v.support_iff p).mpr hp
    exact h ⟨i,hi⟩

theorem anchors :
    ∀ x, 0 < mult (both u v) x → Last (both u v) x → entry (both a b) x = false := by
  intro x hx ht
  apply Bool.eq_false_iff.mpr
  intro he
  exact (Nat.ne_of_gt (black_has_forward x hx he)) (ht 0)

theorem adjacent_failure :
    0 < mult (both u v) (false,0,-3) ∧
    Next (both u v) (false,0,-3) (true,-1,-2) ∧
    entry (both a b) (false,0,-3) ≠
      (bit (mult (both u v) (true,-1,-2)) ^^ entry (both a b) (true,-1,-2)) := by
  refine ⟨by decide +kernel, ⟨0,rfl,by decide +kernel,?_⟩, by decide +kernel⟩
  intro j hj
  omega

theorem not_consistent : ¬ ConsistentWord 32 candidate :=
  adjacent_obstruction geometry.2.2.1 geometry.2.2.2 (by decide : 14 ≤ 32)
    legal.1 legal.2 adjacent_failure.1 adjacent_failure.2.1 adjacent_failure.2.2

theorem rejected : checkMerged candidate 32 14 = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => not_consistent ((checkMerged_iff geometry.2.2.1 geometry.2.2.2
    (by decide : 14 ≤ 32)).mp h)

end LangtonsAnt.PersistA.MergedInterlacing.Separation
