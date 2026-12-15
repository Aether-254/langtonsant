import EightSignal

/-!
# Unconditional headless classification on eight outer layers

See `stabilizes` for all valid presentations, and `trimmed` for
the direct crop. The time cutoff is existential. Positives have
the stated initial-size and provenance conditions; this is not a
test for arbitrary crops and gives no finite negative certificate.
-/
namespace LangtonsAnt.Pigment.Eight.Verified
open Seal
variable {s t : State} {n : Nat} {ps : List Point}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem footprint : Footprint := by
  unfold Footprint
  decide +kernel

theorem positive (seen : Shell 8 (run s n).board ps)
    (small : Fits s (extent ps)) (yes : signal ps=true) : EventuallyStandard s :=
  Eight.positive seen small yes

theorem stabilizes (hf : FiniteSupport s.board) :
    ∃ M, ∀ n≥M, ∀ ps, Shell 8 (run s n).board ps →
      (signal ps=true ↔ EventuallyStandard s) :=
  stable footprint hf

theorem trimmed (hf : FiniteSupport s.board) :
    ∃ M, ∀ n≥M, ∀ ps, Lists (run s n).board ps →
      (signal (border 8 ps)=true ↔ EventuallyStandard s) := by
  obtain ⟨M,g⟩ := stabilizes hf
  exact ⟨M,fun n j _ l => g n j _ (bordered (by decide) l)⟩

theorem witness (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n ps, Shell 8 (run s n).board ps ∧
      Fits s (extent ps) ∧ signal ps=true :=
  Eight.witness footprint hf

theorem transfer (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board) (h : EventuallyStandard s) :
    ∃ N, ∀ n≥N, ∀ ps, Shell 8 (run s n).board ps →
      ∀ m, Shell 8 (run t m).board ps → EventuallyStandard t :=
  Eight.transfer footprint hs ht h

theorem common (hs : FiniteSupport s.board) (ht : FiniteSupport t.board)
    (h : ∀ K, ∃ n≥K, ∃ m≥K, ∃ ps, Shell 8 (run s n).board ps ∧ Shell 8 (run t m).board ps) :
    EventuallyStandard s ↔ EventuallyStandard t := by
  obtain ⟨N,a⟩ := stabilizes hs
  obtain ⟨M,b⟩ := stabilizes ht
  obtain ⟨n,i,m,j,ps,u,v⟩ := h (N+M)
  exact (a n (by omega) ps u).symm.trans (b m (by omega) ps v)

#print axioms footprint
#print axioms positive
#print axioms stabilizes
#print axioms trimmed
#print axioms witness
#print axioms transfer
#print axioms common
end LangtonsAnt.Pigment.Eight.Verified
