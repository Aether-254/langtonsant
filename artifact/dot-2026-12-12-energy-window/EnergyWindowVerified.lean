import TwelveEnergyWindow
import WideWindowBridge
import SpanFourteenRims
import CertifiedWidthTwelve

namespace LangtonsAnt.Twelve.Certified.Energy17

def captureAdvance : Nat := 17

theorem aligned_window : WideWindow.AlignedSound captureAdvance := by
  intro s X B N hx hf ha hg he
  obtain ⟨j,_,hj⟩ := LangtonsAnt.Twelve.Energy.Certified.embedded_before hx hf ha hg he
  obtain ⟨u,hu⟩ := Subband.embedded_standard hj
  exact ⟨j+u,WidthTen.standard_of_suffix hu⟩

theorem detector_span_twelve (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, WideWindow.fast s 12 5 captureAdvance N = true :=
  WideWindow.fast_twelve_exact s aligned_window (by decide)

theorem detector_span_thirteen (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, WideWindow.fast s 13 6 (captureAdvance+1) N = true :=
  WideWindow.fast_thirteen_exact s aligned_window

theorem highway_iff_wide_window :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, WideWindow.fast s 13 6 (captureAdvance+1) N = true :=
  WideWindow.conjecture_iff_fast_thirteen aligned_window

#print axioms aligned_window
#print axioms detector_span_twelve
#print axioms detector_span_thirteen
#print axioms highway_iff_wide_window

theorem nonstandard_span_fourteen_rim_count
    {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0<m) (hp : 0<P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    m.toNat ≤ (captureAdvance+8)*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ (captureAdvance+8)*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length :=
  WideWindow.span_fourteen_periodic_rim_count aligned_window hf hm hp hh hs hn

#print axioms nonstandard_span_fourteen_rim_count

theorem nonstandard_span_fourteen_ink
    {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    ∃ A : Int, ∀ X≥A, ∀ N : Nat,
      X+(captureAdvance+1:Nat)≤(run s (S+N)).pos.1 →
      ∃ p q : Point, X-6≤p.1 ∧ p.1≤X+(captureAdvance+1:Nat) ∧
        X-6≤q.1 ∧ q.1≤X+(captureAdvance+1:Nat) ∧
        weight p=B ∧ weight q=B+14 ∧
        (run s (S+N+1)).board p=true ∧ (run s (S+N+1)).board q=true :=
  WideWindow.nonstandard_span_fourteen_ink aligned_window span_twelve_standard hf B S hs hn

#print axioms nonstandard_span_fourteen_ink

end LangtonsAnt.Twelve.Certified.Energy17
