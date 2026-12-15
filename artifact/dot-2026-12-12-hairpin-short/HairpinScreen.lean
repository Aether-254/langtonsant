import HairpinFilter
import BilateralElbow

/-!
# The sharp three-edge threshold

The simultaneous catalogue rules out zero, the finite conflict
test rules out one and two, and the analytic infinite staircase
gives every larger length with both physical clocks exact.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n : Nat}

theorem zero (s : State) : ¬ Bridge s 0 := by
  rintro ⟨a,b,v,hg,hf⟩
  have h : Overlap s 0 := ⟨b,a⟩
  exact impossible h (v:=v) (w:=v) ⟨hf,hg⟩ rfl

theorem one (s : State) : ¬Bridge s 1 := by
  intro h
  have := (short_bridges (n:=0) h zero (by decide)).1
  omega

theorem two (s : State) : ¬Bridge s 2 := by
  intro h
  have := (short_bridges (n:=1) h one (by decide)).1
  omega

theorem at_least_three (h : Bridge s n) : 3≤n := by
  by_cases hn : n≤2
  · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact (zero s h).elim
    · exact (one s h).elim
    · exact (two s h).elim
  omega

theorem at_three (h : Bridge s 3) :
    ∃ i j B, (i,j) ∈ exceptions ∧ Chart s 2 i j B ∧
      Course B (roll [true,false]) (run (post B) 2) :=
  (short_bridges (n:=2) h two (by decide)).2

/-- Both endpoint clocks may also be required to be exact. -/
theorem prescribed (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Bridge s n ∧ Physical s n ∧
      Physical (returning s n) n) ↔ 3≤n := by
  constructor
  · rintro ⟨s,_,h,_,_⟩
    exact at_least_three h
  · intro hn
    obtain ⟨s,hs⟩ := all_long n hn
    exact ⟨s,hs.finite,hs.bridge,hs.forward.1,hs.backward.1⟩

theorem attainable (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Bridge s n) ↔ 3≤n := by
  constructor
  · rintro ⟨s,_,h⟩
    exact at_least_three h
  · intro h
    obtain ⟨s,hs,hb,_⟩ := (prescribed n).mpr h
    exact ⟨s,hs,hb⟩

end LangtonsAnt.Bilateral.Hairpin
