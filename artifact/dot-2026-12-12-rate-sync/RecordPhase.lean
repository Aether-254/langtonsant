import RecordCanonical
import RecordFactor

/-!
# Exact 46-tick synchronization of the standard enclosure signal

Each cyclic 46-window in the canonical signal identifies its phase.
At length 45 and below, phases 48 and 49 both start with all zeroes.
-/
namespace LangtonsAnt.FinitePassage.Span.Sync

def marks : Nat := 2^4 ||| 2^37 ||| 2^47 ||| 2^94 |||
  2^108 ||| 2^141 ||| 2^151 ||| 2^198

def key (t : Nat) : Nat := (marks >>> t)%2^46

theorem marks_test {t : Nat} (ht : t<208) :
    marks.testBit t=true ↔ standardPulse t := by
  simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
    standardPulse]
  omega

theorem key_test {t i : Nat} (ht : t<104) (hi : i<46) :
    (key t).testBit i=true ↔ standardPulse (t+i) := by
  rw [key,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and,marks_test (by omega)]

/-- Inverse lookup: for each t<104 put t in the 7-bit slot
(key t)%293, starting with a zero table. The 104 individual
round trips below verify every claimed value. -/
def table : Nat := 73265588990859146331703723003013867057739682747879421752899167067666548017458338478631327475909210155123516055870277055521107761363948224319834801290490234632633304977388200517210477607691565168236353452908530214589247725302461749729511252720602785616781690495679174863790209996909241732266553747669336056812010839939461570486904343124019019838418154864375554715903447457033380310710108725816313030655274327746118490987641087845610486239019507468152997679487339629364732172641064159053165832866672729771848740573715670506820615468926804350147916105581597689992640534321249273170992692816325346906451286744192539924400

def phase (x : Nat) : Nat := (table >>> (7*(x%293)))%128

theorem round_trip :
    (List.range 104).all (fun t => phase (key t)==t)=true := by decide +kernel

theorem phase_key {t : Nat} (ht : t<104) : phase (key t)=t :=
  beq_iff_eq.mp (List.all_eq_true.mp round_trip t (List.mem_range.mpr ht))

theorem unique {t u : Nat} (h : ∀ i<46, standardPulse (t+i) ↔ standardPulse (u+i)) :
    t%104=u%104 := by
  have he : key (t%104) = key (u%104) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<46
    · apply Bool.eq_iff_iff.mpr
      rw [key_test (Nat.mod_lt _ (by decide)) hi,key_test (Nat.mod_lt _ (by decide)) hi]
      have hm := h i hi
      unfold standardPulse at *
      simpa only [Nat.mod_add_mod] using hm
    simp only [key,Nat.testBit_mod_two_pow,decide_eq_false hi,Bool.false_and]
  have ht := congrArg phase he
  rwa [phase_key (Nat.mod_lt _ (by decide)),phase_key (Nat.mod_lt _ (by decide))] at ht

theorem ambiguous (i : Nat) (hi : i<45) :
    ¬standardPulse (48+i) ∧ ¬standardPulse (49+i) := by
  unfold standardPulse;omega

end LangtonsAnt.FinitePassage.Span.Sync

#print axioms LangtonsAnt.FinitePassage.Span.Sync.key_test
#print axioms LangtonsAnt.FinitePassage.Span.Sync.phase_key
#print axioms LangtonsAnt.FinitePassage.Span.Sync.unique
#print axioms LangtonsAnt.FinitePassage.Span.Sync.ambiguous
