import FreshClassification

/-!
A primitive standard word must have length exactly 104. Compare one
104-bit block instead of testing 104 times the unknown period. Every
rejected root yields an explicit finite-board counterexample.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh
open RootWord

def quickMatch (b : List Bool) : Bool :=
  decide (b.length = 104) &&
    (List.range 104).any (fun a => (List.range 104).all (fun n =>
      cyclicBits b (a+n) == certifiedColor n))

theorem standard_root_length {b : List Bool} (hp : LeastReadPeriod b.length (cyclicBits b))
    (h : matchesStandard b = true) : b.length = 104 := by
  obtain ⟨a,_,ha⟩ := (matchesStandard_iff b).1 h
  have he (n : Nat) : cyclicBits b (a+n) = certifiedColor n := by
    have h' := finite_word_standard_extends (a := a) (w := cyclicBits b) hp.1
      (fun j hj => by simpa only [cyclicBits,Nat.mod_mod] using ha j hj) n
    simpa only [cyclicBits,Nat.mod_mod] using h'
  have hu : b.length ≤ 104 := by
    apply RootTail.eventual_period_bounds_least (N := a) hp (by decide)
    intro n hn
    have h1 := he (n-a+104)
    have h2 := he (n-a)
    rw [← Nat.add_assoc,show a+(n-a)=n by omega] at h1
    rw [show a+(n-a)=n by omega] at h2
    rw [h1,h2]
    simp only [certifiedColor,Nat.add_mod_right]
  by_cases hsmall : b.length < 104
  · obtain ⟨j,hj⟩ := highwayWord_no_short_period ⟨b.length,hsmall⟩ hp.1
    have h' := hp.2.1 (a+j.val)
    rw [Nat.add_assoc,he,he] at h'
    exact False.elim (hj h')
  · omega

theorem quickMatch_eq {b : List Bool} (hp : LeastReadPeriod b.length (cyclicBits b)) :
    quickMatch b = matchesStandard b := by
  apply Bool.eq_iff_iff.mpr
  simp only [quickMatch,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨he,a,ha,h⟩
    apply (matchesStandard_iff b).2
    refine ⟨a,by omega,fun n _ => ?_⟩
    have hn := h (n%104) (Nat.mod_lt _ (by decide))
    simpa only [cyclicBits,he,certifiedColor,Nat.add_mod,Nat.mod_mod] using hn
  · intro hm
    have he := standard_root_length hp hm
    obtain ⟨a,ha,h⟩ := (matchesStandard_iff b).1 hm
    exact ⟨he,a,by omega,fun n hn => h n (by omega)⟩

/-- Every failing candidate yields an explicit finite-board counterexample. -/
theorem rejected_realizes {W : Nat} {b : List Bool}
    (h : b ∈ roots W) (hm : quickMatch b = false) :
    let s := wordRealization b.length (cyclicBits b)
    FiniteSupport s.board ∧ CapturedAtWidth W s ∧
      (∀ i, readColor s i = cyclicBits b i) ∧ ¬ EventuallyStandard s := by
  obtain ⟨hs,hr⟩ := geometric_candidate_realizes (mem_geometric_of_root h)
  have hp := (mem_roots.mp h).2.2.least
  refine ⟨wordRealization_finite _ _,hs,hr,?_⟩
  rintro ⟨T,v,_,hstd⟩
  have hh : matchesStandard b = true := by
    apply (matchesStandard_iff b).2
    refine ⟨T%b.length,Nat.mod_lt _ hp.1,fun n _ => ?_⟩
    have he := hstd.2 n
    rw [hr,standardColor_eq_certifiedColor] at he
    simpa only [cyclicBits,Nat.add_mod,Nat.mod_mod] using he
  rw [quickMatch_eq hp,hh] at hm
  contradiction

/-- A supplied witness can be checked on its own, without evaluating
the exponential enumeration. Only a scalar length bound is needed. -/
theorem rejected_witness {W : Nat} {tail : List Bool}
    (hcap : (front ++ tail).length ≤ searchCap W)
    (h : accept W (front ++ tail) = true) (hm : quickMatch (front ++ tail) = false) :
    let b := front ++ tail
    let s := wordRealization b.length (cyclicBits b)
    FiniteSupport s.board ∧ CapturedAtWidth W s ∧
      (∀ i, readColor s i = cyclicBits b i) ∧ ¬ EventuallyStandard s :=
  rejected_realizes (mem_roots.mpr ⟨⟨tail,rfl⟩,hcap,(accept_iff _ _).mp h⟩) hm

def failure (W : Nat) : Option (List Bool) :=
  (roots W).find? (fun b => !quickMatch b)

theorem failure_none (W : Nat) :
    failure W = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s := by
  rw [← classify_iff,classify,failure,List.find?_eq_none,List.all_eq_true]
  constructor
  · intro h b hb
    have := h b hb
    simpa only [quickMatch_eq (mem_roots.mp hb).2.2.least,Bool.not_eq_true',
      Bool.not_eq_false] using this
  · intro h b hb
    simp only [quickMatch_eq (mem_roots.mp hb).2.2.least,h b hb]
    decide

theorem failure_some {W : Nat} {b : List Bool} (h : failure W = some b) :
    let s := wordRealization b.length (cyclicBits b)
    FiniteSupport s.board ∧ CapturedAtWidth W s ∧
      (∀ i, readColor s i = cyclicBits b i) ∧ ¬ EventuallyStandard s := by
  unfold failure at h
  exact rejected_realizes (List.mem_of_find?_eq_some h)
    (by simpa only [Bool.not_eq_true'] using List.find?_some h)

#print axioms quickMatch_eq
#print axioms rejected_realizes
#print axioms rejected_witness
#print axioms failure_none
#print axioms failure_some
end LangtonsAnt.DiagonalStrip.Fresh
