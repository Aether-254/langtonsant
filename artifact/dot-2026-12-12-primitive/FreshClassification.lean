import FreshProjection

/-!
A primitive-root finite classifier. Only suffixes after the six-bit
record factor are enumerated. The period ceiling is an effective bound,
not a claim that this exhaustive search is practical at span ten.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh
open RootWord

def shortCheck (b : List Bool) (q : Nat) : Bool :=
  (List.range b.length).all (fun i => cyclicBits b (i+q) == cyclicBits b i)

theorem shortCheck_iff (b : List Bool) (q : Nat) (hb : 0 < b.length) :
    shortCheck b q = true ↔ ReadPeriod q (cyclicBits b) := by
  simp only [shortCheck,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro h n
    have hh := h (n%b.length) (Nat.mod_lt n hb)
    simpa only [cyclicBits, Nat.add_mod, Nat.mod_mod] using hh
  · exact fun h i _ => h i

def primitive (b : List Bool) : Bool :=
  decide (0 < b.length) &&
    (List.range b.length).all (fun q => decide (q = 0) || !shortCheck b q)

theorem primitive_iff (b : List Bool) :
    primitive b = true ↔ LeastReadPeriod b.length (cyclicBits b) := by
  simp only [primitive,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_,?_⟩
    · intro i
      simp only [cyclicBits,Nat.add_mod_right]
    · intro q hq hr
      by_cases hsmall : q < b.length
      · have hh := (shortCheck_iff b q hb).2 hr
        rcases h q hsmall with hzero|hf
        · omega
        · simp [hh] at hf
      · omega
  · intro h
    refine ⟨h.1,fun q hq => ?_⟩
    by_cases hz : q = 0
    · exact Or.inl hz
    · right
      cases he : shortCheck b q
      · rfl
      · have := h.2.2 q (by omega) ((shortCheck_iff b q h.1).1 he)
        omega

def accept (W : Nat) (b : List Bool) : Bool :=
  let d := magnitude b.length (cyclicBits b)
  decide (2 ≤ d ∧ d ≤ quotaLimit W ∧ 8*d ≤ b.length ∧ b.length ≤ d * coefficient W) &&
    primitive b && checkDiagonalGeometry W b && checkConsistentWord b.length (cyclicBits b)

theorem accept_iff (W : Nat) (b : List Bool) :
    accept W b = true ↔ RootBounds W b.length (cyclicBits b) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,primitive_iff,
    checkDiagonalGeometry_iff,checkConsistentWord_iff]
  constructor
  · rintro ⟨⟨⟨⟨hu,hs,hl,hh⟩,hp⟩,hg⟩,hc⟩
    exact ⟨hp,hc,hg,hu,hs,hl,hh⟩
  · intro h
    exact ⟨⟨⟨⟨h.nonunit,h.small,h.low,h.high⟩,h.least⟩,h.shape⟩,h.consistent⟩

def roots (W : Nat) : List (List Bool) :=
  ((binaryWords (searchCap W - 6)).map (front ++ ·)).filter (accept W)

private theorem length_of_mem_binary {b : List Bool} {n : Nat}
    (h : b ∈ binaryWords n) : b.length ≤ n := by
  induction n generalizing b with
  | zero =>
    simp only [binaryWords,List.mem_singleton] at h
    rw [h]; exact Nat.le_refl _
  | succ n ih =>
    rw [binaryWords,List.mem_cons,List.mem_append] at h
    rcases h with rfl | h | h
    · exact Nat.zero_le _
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih hc)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih hc)

theorem mem_roots {W : Nat} {b : List Bool} :
    b ∈ roots W ↔ (∃ tail, b = front ++ tail) ∧ b.length ≤ searchCap W ∧
      RootBounds W b.length (cyclicBits b) := by
  rw [roots,List.mem_filter,accept_iff,List.mem_map]
  constructor
  · rintro ⟨⟨tail,ht,rfl⟩,hb⟩
    refine ⟨⟨tail,rfl⟩,?_,hb⟩
    have ht' := length_of_mem_binary ht
    have hp := hb.low
    have hu := hb.nonunit
    have h16 : 16 ≤ (front ++ tail).length := by omega
    rw [List.length_append,show front.length = 6 by rfl] at h16 ⊢
    omega
  · rintro ⟨⟨tail,rfl⟩,hcap,hb⟩
    refine ⟨⟨tail,mem_binaryWords_of_length ?_,rfl⟩,hb⟩
    rw [List.length_append,show front.length = 6 by rfl] at hcap
    omega

theorem mem_geometric_of_root {W : Nat} {b : List Bool} (h : b ∈ roots W) :
    b ∈ geometricCandidates W := by
  obtain ⟨_,hcap,hb⟩ := mem_roots.mp h
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨mem_binaryWords_of_length
    (Nat.le_trans hcap (Nat.min_le_right _ _)),?_⟩,(checkDiagonalGeometry_iff W b).2 hb.shape⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true hb.least.1,(checkConsistentWord_iff _ _).2 hb.consistent⟩

/-- Project every finite-support captured orbit into the smaller list. -/
theorem captured_root {s : State} {W : Nat}
    (hf : FiniteSupport s.board) (hs : CapturedAtWidth W s) :
    ∃ t : Nat, ∃ b ∈ roots W, ∀ i, readColor s (t+i) = cyclicBits b i := by
  obtain ⟨t,p,hcap,hf',hb⟩ := project hf hs
  let w := fun i => readColor s (t+i)
  have hw : cyclicBits (prefixBits p w) = w := prefix_cyclic hb.least.1 hb.least.2.1
  have h6 : 6 ≤ p := by have := hb.nonunit; have := hb.low; omega
  obtain ⟨tail,ht,_⟩ := prefix_front h6 hf'
  refine ⟨t,prefixBits p w,mem_roots.mpr ⟨⟨tail,ht⟩,?_,?_⟩,?_⟩
  · rw [prefix_length]; exact hcap
  · rw [prefix_length,hw]; exact hb
  · rw [hw]; exact fun _ => rfl

/-- A failed test produces a concrete captured finite-support realization;
the opposite implication is not just a necessary-word overapproximation. -/
def classify (W : Nat) : Bool := (roots W).all matchesStandard

theorem classify_eq (W : Nat) : classify W = classifyWidth W := by
  apply Bool.eq_iff_iff.mpr
  rw [classify,classifyWidth,List.all_eq_true,List.all_eq_true]
  constructor
  · intro hall b hb
    obtain ⟨hcapt,hr⟩ := geometric_candidate_realizes hb
    obtain ⟨t,c,hc,hread⟩ := captured_root (wordRealization_finite _ _) hcapt
    obtain ⟨a,_,hmatch⟩ := (matchesStandard_iff c).1 (hall c hc)
    have hp := (mem_roots.mp hc).2.2.least.1
    have hext (n : Nat) : cyclicBits c (a+n) = certifiedColor n := by
      have he := finite_word_standard_extends (a := a) (w := cyclicBits c) hp
        (fun j hj => by simpa only [cyclicBits,Nat.mod_mod] using hmatch j hj) n
      simpa only [cyclicBits,Nat.mod_mod] using he
    apply (matchesStandard_iff b).2
    refine ⟨(t+a)%b.length,Nat.mod_lt _ (mem_geometricCandidates hb).1,fun n _ => ?_⟩
    have h := hread (a+n)
    rw [hr,hext,← Nat.add_assoc] at h
    simpa only [cyclicBits,Nat.add_mod,Nat.mod_mod] using h
  · exact fun h b hb => h b (mem_geometric_of_root hb)

theorem classify_iff (W : Nat) :
    classify W = true ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s := by
  rw [classify_eq,classifyWidth_iff]

#print axioms primitive_iff
#print axioms accept_iff
#print axioms mem_roots
#print axioms captured_root
#print axioms classify_eq
#print axioms classify_iff
end LangtonsAnt.DiagonalStrip.Fresh
