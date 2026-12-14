import RootProfile

/-!
# Reduction to a white origin

After translation and rotation, reflection in the vertical axis and
complementing all colors (if necessary) keep the visits while making
the root white. The auxiliary board may have infinite support.
-/

namespace LangtonsAnt.RangePower.Root.Profile

variable {c L n m : Nat} {s : State} {p : Point}

theorem good_white (h : Canonical s) (hw : s.board O=false) : white.Good s := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.1];rfl
  · rw [h.1];rfl
  · exact h.2.symm
  · intro p hp
    change (2^0 : Nat).testBit (Tape.key p)=true at hp
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hp
    have he : p=O := Tape.key_injective hp.symm
    rw [he,hw]
    rfl

theorem turn_white (h : Canonical s) :
    ∃ t, white.Good t ∧ ∀ k, visits t k O=visits s k O := by
  cases hb : s.board O
  · exact ⟨s,good_white h hb,fun _ => rfl⟩
  · have hc : Canonical (mirror s) := by
      simp [Canonical,mirror,StripRow.view,StripRow.dir,StripRow.point,StripRow.signed,
        h.1,h.2,O]
    have hw : (mirror s).board O=false := by
      change (!s.board O)=false
      rw [hb];rfl
    refine ⟨mirror s,good_white hc hw,?_⟩
    intro k
    exact mirror_visits s k O

theorem uniform_bounds (hc : scan m 0 0 0 white=true)
    (hd : 11*L < 100*c) (h : Through s p c L n) :
    Bounds c L n (visits s n p) := by
  by_cases hn : 0 < n
  · have hh : 0 < c := by omega
    obtain ⟨t,ht,he⟩ := turn_white (normalized s p (start hh hn h))
    have hl : Ledger c L 0 0 n t := by
      intro k hk
      rw [Nat.zero_add,Nat.zero_add,he,normalized_visits]
      exact h _ hk
    have hu := scan_bounds hc (by decide) ht hd (by simp) hl
    rwa [Nat.zero_add,Nat.zero_add,he,normalized_visits] at hu
  · simp [Bounds,show n=0 by omega,visits,DiagonalStrip.visitTimes,grade]

/-- Strict tests on finitely many prefixes admit one slightly higher
rational threshold, with a denominator chosen from the horizon. -/
theorem strict_lift (h : Rising s p 100 11 n) :
    Through s p (11*n+1) (100*n) n := by
  intro k hk
  by_cases he : 0 < k
  · have hu := Nat.mul_le_mul_left n
      (show 11*k+1 ≤ 100*visits s k p from h k he hk)
    rw [Nat.mul_add,Nat.mul_one,show n*(11*k)=11*n*k by ac_rfl,
        show n*(100*visits s k p)=100*n*visits s k p by ac_rfl] at hu
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · simp [show k=0 by omega]

theorem covered (hc : scan m 0 0 0 white=true) : Covered 100 11 305 15 := by
  intro s p n h
  have hb := uniform_bounds hc (by omega) (strict_lift h)
  exact ⟨hb.1,hb.2.1⟩

end LangtonsAnt.RangePower.Root.Profile
