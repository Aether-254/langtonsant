import TwelveEnergyCheck
import TwelveTimed

/-!
# Semantics of the distance-limited replay

Every non-timeout refines the already-verified ordinary paired replay,
and its observed footprint fits the claimed bound. In particular the
extra distance check cannot create a false wall or seed.
-/
namespace LangtonsAnt.Twelve.Energy

theorem capped_refines {cap k b x H : Nat} {east : Bool}
    (h : capped cap k b x H east ≠ .timeout) :
    capped cap k b x H east = paired k b x H east ∧
    clearBefore cap k b x H east = true := by
  induction k generalizing b x H east with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    rw [capped] at h
    rw [capped,paired,clearBefore]
    by_cases h₁ : inBand H = true
    case neg => simp [h₁]
    simp only [h₁,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h ⊢
    by_cases h₂ : x = 0
    · simp [h₂]
    simp only [beq_iff_eq,h₂,↓reduceIte] at h ⊢
    by_cases h₃ : isSeed b x H east = true
    · simp [h₃]
    simp only [h₃,Bool.or_eq_true,beq_iff_eq,h₂,Bool.false_eq_true,or_self,↓reduceIte] at h ⊢
    by_cases h₄ : cap ≤ x
    · simp [h₄] at h
    rw [ite_eq_right h₄] at h
    rw [ite_eq_right h₄,ite_eq_right h₄]
    split at h
    next he => simp [he]
    next he =>
      simp only [he]
      exact ih h

theorem timed_launch {s : State} {X B : Int} {a b t N k cap : Nat}
    (hs : Guard s X B N) (ht : t ≤ N) (hn : X+cap ≤ (run s N).pos.1)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board b) :
    Timed s X B a t N (launch cap k b (weight (run s t).pos-B)) := by
  unfold launch
  by_cases he : capped cap k b 1 ((weight (run s t).pos-B).toNat+1) true = .timeout
  · rw [he];trivial
  obtain ⟨eq,hc⟩ := capped_refines he
  rw [eq]
  exact timed_replay hs ht hn hx hd ha hz hc

#print axioms timed_launch

end LangtonsAnt.Twelve.Energy

