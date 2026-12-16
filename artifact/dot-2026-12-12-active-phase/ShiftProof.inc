namespace RecoveryMask
def compactShift (f d : Nat) (o v : Point) : Bool :=
  decide (weight o ≤ 0) && afterFlip (highwaySeed.translate v) f
    (boundedEntry (weight v) (weight o + weight v) (highwaySeed.translate (addPoint v o)) d)

theorem compactShift_sound {f d : Nat} {o v : Point} (h : compactShift f d o v = true) :
    checkShiftedRecovery f d o v = true := by
  rw [compactShift,Bool.and_eq_true] at h
  have e : ((flippedAt f).translate v).toState =
      flipCell (run (highwaySeed.translate v).toState f)
      (run (highwaySeed.translate v).toState f).pos := by
    rw [FiniteState.toState_translate,flippedAt_toState,← flipCell_translate,
      FiniteState.toState_translate,translate_run]
    rfl
  have hs := afterFlip_sound e h.2
  have hb := boundedEntry_sound hs.2
  simp only [checkShiftedRecovery,Bool.and_eq_true]
  exact ⟨⟨⟨h.1,hs.1⟩,hb.1⟩,hb.2⟩
end RecoveryMask
