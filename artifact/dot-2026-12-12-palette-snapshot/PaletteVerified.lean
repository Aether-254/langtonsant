import FrontierPalette
import PaletteStable

/-!
# Certified snapshot test: no extra certificate assumptions

A single true flag certifies an earlier finite starting state only
given same-orbit reachability and the displayed doubling of radius.
The cutoff in `stabilizes` is existential; this is not a negative
finite-time decision procedure.
-/
namespace LangtonsAnt.Palette.Verified
set_option maxHeartbeats 0

theorem route : RouteRule := by
  intro s n X ns start fresh
  exact road ns start fresh

theorem two_snapshots {s t : FiniteState} {X : Int}
    (later : ∃ n, run s.toState n=t.toState)
    (pass : test X s t=true) : EventuallyStandard s.toState :=
  from_test route later pass

theorem positive {s t : FiniteState} (later : ∃ n, run s.toState n=t.toState)
    (large : 2*radius s≤radius t) (pass : watch t=true) :
    EventuallyStandard s.toState :=
  watch_sound route later large pass

theorem witness (s : FiniteState) :
    EventuallyStandard s.toState ↔
      ∃ n, 2*radius s≤radius (s.run n) ∧ watch (s.run n)=true :=
  watch_witness route s

theorem stabilizes (s : FiniteState) :
    ∃ N, ∀ n≥N, (watch (s.run n)=true ↔ EventuallyStandard s.toState) :=
  watch_limit route s

theorem reduction :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, ∀ n≥N, watch (s.run n)=true :=
  all_late route

#print axioms route
#print axioms two_snapshots
#print axioms positive
#print axioms witness
#print axioms stabilizes
#print axioms reduction
end LangtonsAnt.Palette.Verified
