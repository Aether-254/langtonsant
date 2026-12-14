import RecordAligned

/-!
# The standard untagged record signal is primitive of period 104

The four departure phases are 4, 37, 47, 94 in the reference word.
Their cyclic gaps are 33, 10, 47, 14. In particular the ordered
pair at separation 33 is unique, even without axis information.
-/
namespace LangtonsAnt.FinitePassage.Span

def standardPulse (i : Nat) : Prop :=
  i%104=4 ∨ i%104=37 ∨ i%104=47 ∨ i%104=94

variable {s : State} {T U q : Nat} {v : Point} {a b c d : Int}

theorem standard_phase (h : StandardHighwayFrom s T v) (a b c d : Int) :
    ∃ N≥T, ∀ t≥N, record s a b c d t=true ↔ standardPulse (t-T) := by
  obtain ⟨K,hK⟩ := standard_aligned h a b c d
  refine ⟨T+104*K,by omega,?_⟩
  intro t ht
  have he := hK ((t-T)/104) (by omega)
  have hh : (t-T)%104∈events s a b c d (T+104*((t-T)/104)) 104 ↔
      record s a b c d t=true := by
    rw [events,List.mem_filter,List.mem_range]
    simp only [Nat.mod_lt _ (by decide : 0<104), true_and]
    rw [show T+104*((t-T)/104)+(t-T)%104=t by omega]
  rw [←hh,he]
  simp [Stencil.offsets,standardPulse]

theorem standard_marker (h : StandardHighwayFrom s T v) (a b c d : Int) :
    ∃ N≥T, ∀ t≥N,
      (record s a b c d t=true ∧ record s a b c d (t+33)=true) ↔ (t-T)%104=4 := by
  obtain ⟨N,hN,hn⟩ := standard_phase h a b c d
  refine ⟨N,hN,fun t ht => ?_⟩
  rw [hn t ht,hn (t+33) (by omega),standardPulse,standardPulse]
  omega

theorem SignalCycle.standard_divides (hc : SignalCycle s a b c d U q)
    (h : StandardHighwayFrom s T v) : 104∣q := by
  obtain ⟨N,hN,hm⟩ := standard_marker h a b c d
  let t := T+104*(N+U)+4
  have ht : N≤t := by dsimp [t];omega
  have hu : U≤t := by dsimp [t];omega
  have h₁ := (hm t ht).mpr (by dsimp [t];omega)
  have h₂ := (hm (t+q) (by omega)).mp (by
    rw [hc t hu,show t+q+33=t+33+q by omega,hc _ (by omega)]
    exact h₁)
  dsimp [t] at h₂
  omega

theorem standard_period_iff (h : StandardHighwayFrom s T v) (a b c d : Int) (q : Nat) :
    (∃ U, SignalCycle s a b c d U q) ↔ 104∣q := by
  constructor
  · rintro ⟨_,hc⟩
    exact hc.standard_divides h
  rintro ⟨k,rfl⟩
  obtain ⟨U,_,hc,_⟩ := event_schedule h.1 a b c d
  exact ⟨U,fun _ ht => (show SignalCycle s a b c d U 104 from hc).iterate ht k⟩

theorem standard_least_period (h : StandardHighwayFrom s T v) (a b c d : Int) :
    (∃ U, SignalCycle s a b c d U 104) ∧
    ∀ q>0, ∀ U, SignalCycle s a b c d U q → 104≤q :=
  ⟨(standard_period_iff h a b c d 104).mpr (Nat.dvd_refl _),
   fun _ hq _ hc => Nat.le_of_dvd hq (hc.standard_divides h)⟩

theorem blank_record_period (a b c d : Int) (q : Nat) :
    (∃ U, SignalCycle blank a b c d U q) ↔ 104∣q :=
  standard_period_iff blank_standard a b c d q

theorem seed_record_period (a b c d : Int) (q : Nat) :
    (∃ U, SignalCycle highwaySeed.toState a b c d U q) ↔ 104∣q :=
  standard_period_iff highwaySeed_standard a b c d q

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.standard_phase
#print axioms LangtonsAnt.FinitePassage.Span.standard_marker
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.standard_divides
#print axioms LangtonsAnt.FinitePassage.Span.standard_period_iff
#print axioms LangtonsAnt.FinitePassage.Span.standard_least_period
#print axioms LangtonsAnt.FinitePassage.Span.blank_record_period
#print axioms LangtonsAnt.FinitePassage.Span.seed_record_period
