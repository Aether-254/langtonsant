import DiagonalStripGeometricCandidates
import PeriodicWordReduction

namespace LangtonsAnt.DiagonalStrip

/-- States whose time tails fit in a diagonal strip of the supplied width. -/
def CapturedAtWidth (W : Nat) (s : State) : Prop :=
  ∃ a : Bool, ∃ B : Int, ∃ T : Nat, ∀ n, T ≤ n →
    B ≤ transverse a (run s n).pos ∧ transverse a (run s n).pos ≤ B+W

theorem mem_geometricCandidates {W : Nat} {b : List Bool}
    (h : b ∈ geometricCandidates W) :
    0 < b.length ∧ ConsistentWord b.length (cyclicBits b) ∧
      checkDiagonalGeometry W b = true := by
  obtain ⟨hm,hg⟩ := List.mem_filter.mp h
  have hc := (List.mem_filter.mp hm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkConsistentWord_iff] at hc
  exact ⟨hc.1,hc.2,hg⟩

/-- Every retained word has a finite-support realization captured in the same
width, with the prescribed read sequence from time zero. -/
theorem geometric_candidate_realizes {W : Nat} {b : List Bool}
    (h : b ∈ geometricCandidates W) :
    CapturedAtWidth W (wordRealization b.length (cyclicBits b)) ∧
      ∀ n, readColor (wordRealization b.length (cyclicBits b)) n = cyclicBits b n := by
  obtain ⟨hp,hc,hg⟩ := mem_geometricCandidates h
  obtain ⟨a,hv,hspan⟩ := (checkDiagonalGeometry_iff W b).1 hg
  let p := b.length
  let w := cyclicBits b
  let heights := (List.range p).map (fun i => transverse a (wordPos w i))
  have hmem (i : Nat) (hi : i < p) : transverse a (wordPos w i) ∈ heights :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have hne : heights ≠ [] := fun e => by
    have h0 := hmem 0 hp
    rw [e] at h0
    exact List.not_mem_nil h0
  let B := heights.min hne
  have hB : B ∈ heights := List.min_mem hne
  obtain ⟨j,hj,hBj⟩ := List.mem_map.mp hB
  have hj' := List.mem_range.mp hj
  constructor
  · refine ⟨a,B,0,?_⟩
    intro n _
    rw [hc.realization_run hp]
    change B ≤ transverse a (wordPos (repeatWord p w) (p*(2*p)+n)) ∧
      transverse a (wordPos (repeatWord p w) (p*(2*p)+n)) ≤ B+W
    let k := p*(2*p)+n
    rw [repeatWord_position hc.1]
    have hk : k % p < p := Nat.mod_lt _ hp
    rw [show wordPos (repeatWord p w) (k%p) = wordPos w (k%p) from
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hk))]
    have htranslate (x v : Point) (d : Int) (hd : transverse a v = 0) :
        transverse a (addPoint x (scalePoint v d)) = transverse a x := by
      cases a
      · simp only [transverse, Bool.false_eq_true, ite_false] at hd ⊢
        have he : v.1 = v.2 := by omega
        simp [addPoint, scalePoint, he]
        omega
      · simp only [transverse, ite_true] at hd ⊢
        have he : v.2 = -v.1 := by omega
        simp [addPoint, scalePoint, he, Int.mul_neg]
        omega
    rw [htranslate _ _ _ hv]
    exact ⟨List.min_le_of_mem (hmem _ hk), by
      have hx := hspan (k%p) hk j hj'
      change transverse a (wordPos w (k%p)) - transverse a (wordPos w j) ≤ (W : Int) at hx
      rw [hBj] at hx
      omega⟩
  · intro n
    rw [hc.realization_reads hp]
    simp only [cyclicBits, Nat.mod_mod]

/-- The modular finite check makes no assumption that the candidate period is
minimal or that time zero is in the certified standard phase. -/
def matchesStandard (b : List Bool) : Bool :=
  (List.range b.length).any fun a =>
    (List.range (104*b.length)).all fun n =>
      cyclicBits b (a+n) == certifiedColor n

theorem matchesStandard_iff (b : List Bool) :
    matchesStandard b = true ↔
    ∃ a < b.length, ∀ n < 104*b.length, cyclicBits b (a+n) = certifiedColor n := by
  simp [matchesStandard, List.any_eq_true, List.all_eq_true]

private theorem standard_of_shifted_reads {s : State} {t : Nat}
    (h : ∀ n, readColor s (t+n) = certifiedColor n) : EventuallyStandard s := by
  let u := run s t
  let v := normalize u.dir u.pos u
  have hp : v.pos = (0,0) := by
    change rotatePoint (inverseRotation u.dir) (addPoint (negPoint u.pos) u.pos) = (0,0)
    have h0 : addPoint (negPoint u.pos) u.pos = (0,0) := by
      apply Prod.ext <;> simp only [addPoint, negPoint] <;> omega
    rw [h0, rotatePoint_zero]
  have hd : v.dir = .north := by
    change rotateDir (inverseRotation u.dir) u.dir = .north
    simpa only [rotateDir_north] using rotateDir_inverse u.dir .north
  have hr (n : Nat) : readColor v n = standardColor n := by
    rw [show readColor v n = readColor u n from normalize_readColor _ _ _ _,
      standardColor_eq_certifiedColor]
    simpa only [u, readColor, run_add] using h n
  have hv : EventuallyStandard v :=
    ⟨0,(-2,-2),by simp [DiagonalDrift],standard_reads_highway hp hd hr⟩
  have hu := hv.pose u.dir u.pos
  rw [show pose u.dir u.pos v = u from pose_normalize _ _ _] at hu
  exact EventuallyStandard.of_run hu

/-- The boolean uses an enormous explicit finite bound; the theorem proves an
exact reduction and does not evaluate the width-ten search. -/
def classifyWidth (W : Nat) : Bool := (geometricCandidates W).all matchesStandard

theorem classifyWidth_iff (W : Nat) :
    classifyWidth W = true ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s := by
  rw [classifyWidth, List.all_eq_true]
  constructor
  · intro h s hf hs
    obtain ⟨a,B,T,hs⟩ := hs
    have hrotate : ∃ r : Direction, ∀ n, T ≤ n →
        B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+W := by
      cases a
      · refine ⟨.west,fun n hn => ?_⟩
        rw [rotate_run]
        have hh := hs n hn
        simp only [transverse, Bool.false_eq_true, ite_false] at hh
        change B ≤ -(run s n).pos.2 + (run s n).pos.1 ∧
          -(run s n).pos.2 + (run s n).pos.1 ≤ B+W
        omega
      · refine ⟨.north,fun n hn => ?_⟩
        rw [rotate_run]
        exact hs n hn
    obtain ⟨r,hr⟩ := hrotate
    obtain ⟨t,m,b,_,hb,_,_,_,hread⟩ :=
      eventual_strip_geometric_word _ B W T (finiteSupport_rotate hf r) hr
    obtain ⟨a,_,ha⟩ := (matchesStandard_iff b).1 (h b hb)
    obtain ⟨hp,_,_⟩ := mem_geometricCandidates hb
    have hext (n : Nat) : cyclicBits b (a+n) = certifiedColor n := by
      have he := finite_word_standard_extends (a := a) (w := cyclicBits b) hp
        (fun j hj => by simpa only [cyclicBits, Nat.mod_mod] using ha j hj) n
      simpa only [cyclicBits, Nat.mod_mod] using he
    apply standard_of_shifted_reads (t := t+a)
    intro n
    rw [Nat.add_assoc, ← rotate_readColor r s, hread, hext]
  · intro h b hb
    obtain ⟨hc,hr⟩ := geometric_candidate_realizes hb
    obtain ⟨T,v,_,hstd⟩ := h _ (wordRealization_finite _ _) hc
    obtain ⟨hp,_,_⟩ := mem_geometricCandidates hb
    apply (matchesStandard_iff b).2
    refine ⟨T%b.length, Nat.mod_lt _ hp, fun n _ => ?_⟩
    have he := hstd.2 n
    rw [hr, standardColor_eq_certifiedColor] at he
    simpa only [cyclicBits, Nat.add_mod, Nat.mod_mod] using he

#print axioms geometric_candidate_realizes
#print axioms matchesStandard_iff
#print axioms classifyWidth_iff

end LangtonsAnt.DiagonalStrip
