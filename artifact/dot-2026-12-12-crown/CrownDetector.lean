import CrownReplay
import RecordDetector

/-! Eliminate the penultimate roof endpoint without extending the
raised floor. The crown check also tests the forced continuation
beyond the offending contact; its small roof premise is global. -/
namespace LangtonsAnt.Oblique.Crown
open WidthTen DiagonalStrip

variable {s : State} {X Y : Int} {N k : Nat} {D : Row → Prop}

theorem detector (hr : Roster D) (htm : TimedRight D k) (hs : Record.Safe k D)
    (h0 : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hf : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+11 →
      Y ≤ weight (run s i).pos)
    (hg : ∀ i, i ≤ N → X+6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+16 →
      Y+2 ≤ weight (run s i).pos)
    (hu : ∀ i, X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+15 →
      weight (run s i).pos ≤ Y+14)
    (ht : ∀ i, (run s i).pos.1 = X+16 → weight (run s i).pos ≤ Y+15)
    (he : X+17 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨M,hm,hx,_,hfirst⟩ := Gap.first_edge h0 he
  have hroof (j : Nat) : Protected (X+14) (Y+10) (run s j) := by
    unfold Protected above
    have := hu j
    have := ht j
    omega
  apply Record.detector (N:=M) hr htm hs h0 hw ha (fun i hi => hf i (by omega))
    (fun i hi => hg i (by omega)) _ (by omega)
  intro i hi h₀ h₁
  by_cases h : (run s i).pos.1 ≤ X+15
  · exact hu i h₀ h
  have hh := ht i (by omega)
  by_cases hc : weight (run s i).pos ≤ Y+14
  · exact hc
  have hlt : i<M := by
    by_cases heq : i=M
    · subst i;omega
    · omega
  exact (obstruct (A:=X+14) (Y:=Y+10) (i:=i) (by omega : s.pos.1 < X+14)
    (fun p hp => hw p (by omega)) (by omega)
    (fun j hj => by have := hfirst j (by omega); omega) hroof (by omega) (by omega)).elim

end LangtonsAnt.Oblique.Crown
