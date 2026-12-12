import RecordWindow
import GapDetector

/-! Superpose two finite windows. The first requires a ceiling through
X+16 only. Its sole missing endpoint is exactly the upper record handled
by the second, using the elevated floor from X+6. -/
namespace LangtonsAnt.Oblique.Record
open WidthTen DiagonalStrip

variable {s : State} {X Y : Int} {N k : Nat} {D : Row → Prop}

theorem detector (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h0 : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hf : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+11 →
      Y ≤ weight (run s i).pos)
    (hg : ∀ i, i ≤ N → X+6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+16 →
      Y+2 ≤ weight (run s i).pos)
    (hu : ∀ i, i ≤ N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+16 →
      weight (run s i).pos ≤ Y+14) (he : X+17 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨M,hm,hx,hd,hfirst⟩ := Gap.first_edge h0 he
  by_cases heq : weight (run s M).pos ≤ Y+14
  · obtain ⟨j,_,hj⟩ := Gap.finite (N:=M) h0 hw ha (fun i hi => hf i (by omega))
      (fun i hi hl hh => by
        by_cases h : i=M
        · subst i; exact heq
        · have := hfirst i (by omega); exact hu i (by omega) hl (by omega))
      (Int.le_of_eq hx.symm)
    obtain ⟨u,hv⟩ := Subband.embedded_standard hj
    exact ⟨j+u,standard_of_suffix hv⟩
  have hi : weight (run s M).pos = Y+15 := by
    cases M with
    | zero => rw [run_zero] at hx;omega
    | succ t =>
      have h : (run s (t+1)).pos = move (run s t).pos .east := by rw [←hd];rfl
      rw [h] at hx heq ⊢
      simp only [move] at hx
      have := hu t (by omega) (by omega) (by omega)
      simp only [move,weight] at this heq ⊢
      omega
  apply captured (X:=X+8) (B:=Y+3) (N:=M) hr htm hs
    (by omega) (fun p hp => hw p (by omega)) (by omega) _ (by omega) hd (by omega)
    (fun i hi => by have := hfirst i hi;omega)
  intro i hmi hxi
  have := hfirst i hmi
  have := hg i (by omega) (by omega) (by omega)
  have := hu i (by omega) (by omega) (by omega)
  omega

end LangtonsAnt.Oblique.Record
