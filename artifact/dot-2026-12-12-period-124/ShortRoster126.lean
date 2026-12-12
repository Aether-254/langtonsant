import Period126Verified
import ShortRoster

namespace LangtonsAnt.Period104Certified

theorem shortCheck_iff_126 (P : Nat) (w : Nat→Bool) (hP : P<126) :
    shortCheck P w=true ↔ ConsistentWord P w := by
  by_cases hs : P<120
  · exact shortCheck_iff P w hs
  · constructor
    · intro h
      have hlen : P=104 := by
        simp only [shortCheck,Bool.and_eq_true,decide_eq_true_eq] at h
        exact h.1
      omega
    · intro h
      have hlen := consistent_period_below_126 h hP
      omega

theorem shortCheck_eq_checkConsistentWord_126 (P : Nat) (w : Nat→Bool) (hP : P<126) :
    shortCheck P w = checkConsistentWord P w := by
  apply Bool.eq_iff_iff.mpr
  rw [shortCheck_iff_126 P w hP,checkConsistentWord_iff]

theorem member_roster_iff_126 (b : List Bool) (hP : b.length<126) :
    b∈roster ↔ ConsistentWord b.length (fun i => b[i]?.getD false) := by
  constructor
  · intro h
    have hlen : b.length=104 := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 h
      exact wordAt_length a
    exact (member_roster_iff b (by omega)).1 h
  · intro h
    have hlen := consistent_period_below_126 h hP
    exact (member_roster_iff b (by omega)).2 h

#print axioms shortCheck_iff_126
#print axioms shortCheck_eq_checkConsistentWord_126
#print axioms member_roster_iff_126

end LangtonsAnt.Period104Certified
