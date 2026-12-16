namespace RecoveryMask.Trail

theorem input_replay :
    trailPackedInput.black.all (fun p => decide (InBox p)) = true ∧
    trailPackedInput.toPacked = initial := by
  have e : trailPackedInput.toState = flipCell (run rotor.toState 1401)
      (run rotor.toState 1401).pos := by
    rw [trailPackedInput,FiniteState.toState_rotate,FiniteState.toState_translate,
      flippedAt_toState,← flipCell_translate,← flipCell_rotate,rotor,
      FiniteState.toState_rotate,FiniteState.toState_translate,rotate_run,translate_run]
    rfl
  have hs := afterFlip_sound e start
  exact ⟨hs.1,same_ok hs.2⟩

theorem to_prefix {guard : Point → Bool} {p : PackedState} {n : Nat}
    (h : check guard target n p = true) :
    checkTrailPrefix guard (-26) trailPackedTarget n p = true := by
  induction n generalizing p with
  | zero => exact quickAgreement_sound h
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rw [checkTrailPrefix,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

end RecoveryMask.Trail
