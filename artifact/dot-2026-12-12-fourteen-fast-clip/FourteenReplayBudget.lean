import FourteenReplayPrefix

namespace LangtonsAnt.Fourteen.ReplayMask

set_option maxHeartbeats 0

/-- Enlarging the far fence does not change a completed blind trace. -/
theorem record_mono {fuel r q q' : Nat} {l h : Int} {dir : Direction}
    (hle : q≤q') (hstop : (record fuel r q l h dir).stop≠.timeout) :
    record fuel r q' l h dir=record fuel r q l h dir := by
  induction fuel generalizing r l h dir with
  | zero => exact False.elim (hstop rfl)
  | succ f ih =>
    by_cases hw : h<0 ∨ 14<h
    · simp [record,hw]
    by_cases hl : l<0
    · simp [record,hw,hl]
    by_cases hq : q≤(l/2).toNat
    · exact False.elim (hstop (by simp [record,hw,hl,hq]))
    have hq' : ¬q'≤(l/2).toNat := by omega
    simp only [record,ite_eq_right hw,ite_eq_right hl,ite_eq_right hq,
      ite_eq_right hq'] at hstop ⊢
    rw [ih hstop]

theorem replayTrace_mono {fuel r e q q' : Nat}
    (hle : q≤q') (hstop : (replayTrace fuel r e q).stop≠.timeout) :
    replayTrace fuel r e q'=replayTrace fuel r e q :=
  record_mono hle hstop

theorem replayTrace_raise {fuel r e q q' : Nat} {t : Trace}
    (hle : q≤q') (h : replayTrace fuel r e q=t) (hstop : t.stop≠.timeout) :
    replayTrace fuel r e q'=t := by
  rw [replayTrace_mono hle (by rwa [h]),h]

theorem flight_mono {n r q q' : Nat} {l h : Int} {dir : Direction} {g : Flight}
    (hle : q≤q') (hs : flight n r q l h dir=some g) :
    flight n r q' l h dir=some g := by
  induction n generalizing r l h dir g with
  | zero => exact hs
  | succ j ih =>
    by_cases hw : h<0 ∨ 14<h
    · simp [flight,hw] at hs
    by_cases hl : l<0
    · simp [flight,hw,hl] at hs
    by_cases hq : q≤(l/2).toNat
    · simp [flight,hw,hl,hq] at hs
    have hq' : ¬q'≤(l/2).toNat := by omega
    let i := 15*(l/2).toNat+h.toNat
    let k := 2^i
    let e := turn (r.testBit i) dir
    let nL := l+dLambda e
    let nH := h+dHeight e
    simp only [flight,ite_eq_right hw,ite_eq_right hl,ite_eq_right hq,
      ite_eq_right hq'] at hs ⊢
    change (flight j (r ^^^ k) q nL nH e).map (fun z => z.prepend k)=some g at hs
    change (flight j (r ^^^ k) q' nL nH e).map (fun z => z.prepend k)=some g
    cases he : flight j (r ^^^ k) q nL nH e with
    | none => rw [he] at hs; contradiction
    | some t =>
      rw [he] at hs
      rw [ih he]
      exact hs

theorem replayFlight_raise {n r e q q' : Nat} {g : Flight}
    (hle : q≤q') (hf : replayFlight n r e q=some g) :
    replayFlight n r e q'=some g :=
  flight_mono hle hf

#print axioms replayTrace_mono
#print axioms replayTrace_raise
#print axioms replayFlight_raise
end LangtonsAnt.Fourteen.ReplayMask
