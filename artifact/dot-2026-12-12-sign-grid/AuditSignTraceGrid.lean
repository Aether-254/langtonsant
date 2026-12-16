import SignTraceGrid

namespace LangtonsAnt.SignTrace.Grid

example (s z : State) (T U n : Nat) : Strip s z T U n ↔
    ∀ a j, j<n → (Hit s (T+a) j ↔ Hit z (U+a) j) := window

example {s : State} {T : Nat} (h : Forward s T 104) (q : Point) :
    ∃ I : List Nat, I.Nodup ∧ I.length≤26 ∧
      ∀ i, i∈I ↔ T≤i ∧ (run s i).pos=q :=
  visits h (by decide) (by decide : 4∣104) (by decide) q

example {s : State} {T : Nat} (h : Forward s T 104) :
    ∃ J : List (Nat × Nat), J.Nodup ∧ J.length≤1300 ∧ Roster s T 104 J := by
  obtain ⟨J,hn,hl,hr⟩ := mergers h (by decide) (by decide : 4∣104) (by decide)
  exact ⟨J,hn,by omega,hr⟩

example {s : State} (hf : FiniteSupport s.board) (P : Nat) :
    (∃ T, Carries s T P) ↔ ∃ U v, HighwayFrom s U P v := carries_iff hf P

#print axioms bit
#print axioms zero
#print axioms adjacent
#print axioms update
#print axioms row
#print axioms window
#print axioms strips
#print axioms triangular
#print axioms partition
#print axioms symm
#print axioms first
#print axioms transient
#print axioms transience
#print axioms raw_after
#print axioms align
#print axioms active
#print axioms physical
#print axioms next
#print axioms push
#print axioms trap
#print axioms distinct
#print axioms injective
#print axioms roster
#print axioms stripe_eq
#print axioms stripe_bound
#print axioms visits
#print axioms leaves
#print axioms Defect.reverse
#print axioms Defect.hue
#print axioms Defect.off
#print axioms ordered
#print axioms unique_defect
#print axioms Defect.diff
#print axioms card_unique
#print axioms card_ok
#print axioms size
#print axioms defects
#print axioms mergers
#print axioms cutoff
#print axioms backward
#print axioms stable
#print axioms late
#print axioms metric
#print axioms translation_at
#print axioms one_deadline
#print axioms motion
#print axioms criterion
#print axioms finite_board
#print axioms reset_period
#print axioms scalar
#print axioms carries_iff

end LangtonsAnt.SignTrace.Grid
