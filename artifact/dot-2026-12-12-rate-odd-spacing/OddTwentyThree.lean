import OddPeriod

/-!
# Six explicit obligations for spacing 23 (not discharged here).
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

/-- These are the only six numerical conditions for the q=23 specialization:
the countdown starts at 115, encoded position 64*(4+lag)+3, direction
east and empty tag map, with unrestricted northwest background. -/
def Six : Prop :=
  launch 23 1=true ∧ launch 23 3=true ∧ launch 23 5=true ∧
  launch 23 7=true ∧ launch 23 9=true ∧ launch 23 11=true

theorem six_iff : Six ↔ Certified 23 := by
  constructor
  · rintro ⟨h1,h3,h5,h7,h9,h11⟩ d hd hp
    have : d=1 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=9 ∨ d=11 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1
    · exact h3
    · exact h5
    · exact h7
    · exact h9
    · exact h11
  intro h
  exact ⟨h 1 (by decide) (by decide),
    h 3 (by decide) (by decide),
    h 5 (by decide) (by decide),
    h 7 (by decide) (by decide),
    h 9 (by decide) (by decide),
    h 11 (by decide) (by decide)⟩

theorem Six.no_train (h : Six) {v : View} {t : Nat} (hl : v.Legit) :
    ¬v.Gaps t 23 52 :=
  fun p => (six_iff.mp h).exclusion (by decide) (by decide) hl p

theorem Six.period_lower (h : Six) {s : State} {a b c d : Int} {U q : Nat}
    (hc : Span.SignalCycle s a b c d U q) (hs : Span.InkRectangle s a b c d)
    (hq : 0<q) : 25≤q :=
  hc.minimum25_of_corner hs hq (six_iff.mp h)

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.six_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.no_train
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.period_lower
