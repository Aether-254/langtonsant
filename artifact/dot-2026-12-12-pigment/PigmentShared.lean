import PigmentBoard

/-!
# A standard orbit and a nonstandard orbit have disjoint late boards

The compared times need not agree and no relation between the heads
is required. If the first orbit is standard, all sufficiently late
boards of the first avoid every board of the second unless the
second is also standard.
-/
namespace LangtonsAnt.Pigment
open Palette
set_option maxHeartbeats 0
variable {s t : State}

theorem transfer (rule : RouteRule) (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board) (a : EventuallyStandard s) :
    ∃ N, ∀ n≥N, ∀ m, (run s n).board=(run t m).board → EventuallyStandard t := by
  obtain ⟨f,rfl⟩ := finite_form hs
  obtain ⟨g,rfl⟩ := finite_form ht
  obtain ⟨N,accept⟩ := all_presentations a
  obtain ⟨K,big⟩ := late_size f (2*radius g)
  refine ⟨N+K,?_⟩
  intro n h m eq
  have l : Lists (run f.toState n).board (f.run n).black := by
    intro p
    rw [←f.toState_run]
    simp [FiniteState.toState]
  have z := big n (by omega) _ l
  have positive := accept n (by omega) _ l
  rw [eq] at l
  exact board_positive rule ⟨m,l⟩ (fits_iff.mpr (Nat.le_of_lt z)) positive

theorem common (rule : RouteRule) (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board)
    (h : ∀ K, ∃ n≥K, ∃ m≥K, (run s n).board=(run t m).board) :
    EventuallyStandard s ↔ EventuallyStandard t := by
  constructor
  · intro a
    obtain ⟨N,pass⟩ := transfer rule hs ht a
    obtain ⟨n,hn,m,_,eq⟩ := h N
    exact pass n hn m eq
  intro a
  obtain ⟨N,pass⟩ := transfer rule ht hs a
  obtain ⟨n,_,m,hm,eq⟩ := h N
  exact pass m hm n eq.symm

theorem board_reduction (rule : RouteRule) :
    HighwayConjecture ↔
      ∀ s : State, FiniteSupport s.board →
        ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps → flag ps=true := by
  constructor
  · intro h s hs
    obtain ⟨N,limit⟩ := board_limit rule hs
    exact ⟨N,fun n hn ps l => (limit n hn ps l).mpr (h s hs)⟩
  intro h s hs
  obtain ⟨N,accept⟩ := h s hs
  obtain ⟨K,limit⟩ := board_limit rule hs
  obtain ⟨f,r⟩ := finite_form (finiteSupport_run s hs (N+K))
  have l : Lists (run s (N+K)).board f.black := by
    rw [←r]
    intro p
    simp [FiniteState.toState]
  exact (limit _ (by omega) _ l).mp (accept _ (by omega) _ l)

#print axioms transfer
#print axioms common
#print axioms board_reduction
end LangtonsAnt.Pigment
