import FrameOpening

/-!
# Eventual correctness from any displayed frame

Success is stable along any standard trajectory. On a nonstandard
one, the black radius eventually dominates the initial data, which
forces failure. Neither direction asserts a bound on the settling
time or allows a finite negative decision.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette
set_option maxHeartbeats 0
variable {s t : State} {f : FiniteState} {ps : List Point}

theorem grows (f : FiniteState) (D : Nat) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run f.toState n).board ps → D<extent ps := by
  obtain ⟨N,hn⟩ := extent_grows f D
  refine ⟨N,?_⟩
  intro n h ps k
  rw [←f.toState_run] at k
  have list : Lists (f.run n).toState.board (f.run n).black := by
    intro p
    simp [FiniteState.toState]
  rw [k.extent list]
  exact hn n h

theorem stabilizes (rule : RouteRule) (hs : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run s n).board ps →
      (seek ps=true ↔ EventuallyStandard s) := by
  obtain ⟨f,rfl⟩ := finite_form hs
  by_cases e : EventuallyStandard f.toState
  · obtain ⟨N,yes⟩ := all_frames e
    exact ⟨N,fun n h ps k => ⟨fun _ => e,fun _ => yes n h ps k⟩⟩
  obtain ⟨N,large⟩ := grows f (2*radius f)
  refine ⟨N,?_⟩
  intro n h ps k
  exact ⟨positive rule ⟨n,k⟩ (fits_iff.mpr (Nat.le_of_lt (large n h ps k))),
    fun g => (e g).elim⟩

theorem trimmed (rule : RouteRule) (hs : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps →
      (seek (crop ps)=true ↔ EventuallyStandard s) := by
  obtain ⟨N,limit⟩ := stabilizes rule hs
  exact ⟨N,fun n h ps k => limit n h _ (cropped k)⟩

theorem witness (rule : RouteRule) (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔
      ∃ ps, ShownLater s ps ∧ Fits s (extent ps) ∧ seek ps=true := by
  constructor
  · intro a
    obtain ⟨f,rfl⟩ := finite_form hs
    obtain ⟨N,yes⟩ := all_frames a
    obtain ⟨K,big⟩ := grows f (2*radius f)
    have listed : Lists (run f.toState (N+K)).board (f.run (N+K)).black := by
      intro p
      rw [←f.toState_run]
      simp [FiniteState.toState]
    have k := cropped listed
    exact ⟨_,⟨N+K,k⟩,fits_iff.mpr (Nat.le_of_lt (big _ (by omega) _ k)),yes _ (by omega) _ k⟩
  rintro ⟨_,seen,small,h⟩
  exact positive rule seen small h

theorem transfer (rule : RouteRule) (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board) (a : EventuallyStandard s) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run s n).board ps → ShownLater t ps → EventuallyStandard t := by
  obtain ⟨f,rfl⟩ := finite_form hs
  obtain ⟨g,rfl⟩ := finite_form ht
  obtain ⟨N,accept⟩ := all_frames a
  obtain ⟨K,big⟩ := grows f (2*radius g)
  refine ⟨N+K,?_⟩
  intro n h ps show_s show_t
  exact positive rule show_t (fits_iff.mpr (Nat.le_of_lt (big n (by omega) ps show_s)))
    (accept n (by omega) ps show_s)

theorem common (rule : RouteRule) (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board)
    (h : ∀ K, ∃ n≥K, ∃ m≥K, ∃ ps,
      Displays (run s n).board ps ∧ Displays (run t m).board ps) :
    EventuallyStandard s ↔ EventuallyStandard t := by
  constructor
  · intro a
    obtain ⟨N,pass⟩ := transfer rule hs ht a
    obtain ⟨n,hn,m,_,ps,l,r⟩ := h N
    exact pass n hn ps l ⟨m,r⟩
  intro a
  obtain ⟨N,pass⟩ := transfer rule ht hs a
  obtain ⟨n,_,m,hm,ps,l,r⟩ := h N
  exact pass m hm ps r ⟨n,l⟩

#print axioms grows
#print axioms stabilizes
#print axioms trimmed
#print axioms witness
#print axioms transfer
#print axioms common
end LangtonsAnt.Pigment.Frame
