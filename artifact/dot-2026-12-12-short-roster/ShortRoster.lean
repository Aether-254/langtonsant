import Clock42Verified
import PeriodicWordCore

namespace LangtonsAnt.Period104Certified

def shortCheck (P : Nat) (w : Nat→Bool) : Bool :=
  decide (P=104) && (List.range 104).any (fun a =>
    (List.range 104).all (fun i => w i == certifiedColor (a+i)))

theorem shortCheck_iff (P : Nat) (w : Nat→Bool) (hP : P<120) :
    shortCheck P w=true ↔ ConsistentWord P w := by
  simp only [shortCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨rfl,a,ha,hw⟩
    obtain ⟨h,_,_⟩ := standard_word_consistent.growth_shift a
    apply h.congr
    intro i hi
    rw [hw i hi]
    simp [repeatWord,certifiedColor]
  · intro h
    have h' := consistent_period_below_120 h hP
    subst P
    obtain ⟨t,ht,hc⟩ := consistent104_is_cyclic_of_span (checked_band116 104 (by decide)) h
    let a := (104-t)%104
    refine ⟨rfl,a,Nat.mod_lt _ (by decide),fun i hi => ?_⟩
    have he : (t+(a+i))%104=i := by dsimp [a]; omega
    simpa only [he,standardColor_eq_certifiedColor] using hc (a+i)

theorem shortCheck_eq_checkConsistentWord (P : Nat) (w : Nat→Bool) (hP : P<120) :
    shortCheck P w=checkConsistentWord P w := by
  apply Bool.eq_iff_iff.mpr
  rw [shortCheck_iff P w hP,checkConsistentWord_iff]

def wordAt (a : Nat) : List Bool := (List.range 104).map (fun i => certifiedColor (a+i))
def roster : List (List Bool) := (List.range 104).map wordAt

theorem roster_size : roster.length=104 := by simp [roster]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem roster_distinct : roster.Nodup := by decide +kernel

theorem wordAt_length (a : Nat) : (wordAt a).length=104 := by simp [wordAt]

theorem wordAt_get (a i : Nat) (hi : i<104) :
    (wordAt a)[i]?.getD false=certifiedColor (a+i) := by
  simp [wordAt,hi]

theorem member_roster_iff (b : List Bool) (hb : b.length<120) :
    b∈roster ↔ ConsistentWord b.length (fun i => b[i]?.getD false) := by
  rw [← shortCheck_iff b.length (fun i => b[i]?.getD false) hb]
  simp only [roster,List.mem_map,List.mem_range,shortCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨wordAt_length a,a,ha,fun i hi => wordAt_get a i hi⟩
  · rintro ⟨hL,a,ha,he⟩
    refine ⟨a,ha,?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i<104
    · have h1 : i<(wordAt a).length := by simpa only [wordAt_length] using hi
      have h2 : i<b.length := by omega
      rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
      have h := (wordAt_get a i hi).trans (he i hi).symm
      simpa only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,Option.getD_some] using congrArg some h
    · rw [List.getElem?_eq_none (by rw [wordAt_length]; omega),List.getElem?_eq_none (by omega)]

#print axioms shortCheck_eq_checkConsistentWord
#print axioms roster_distinct
#print axioms member_roster_iff

end LangtonsAnt.Period104Certified
