import DiagonalStripFiniteCandidates

namespace LangtonsAnt.DiagonalStrip

/-- The transverse projection in either orientation of a diagonal strip. -/
def transverse (sumAxis : Bool) (p : Point) : Int :=
  if sumAxis then p.1 + p.2 else p.1 - p.2

/-- A necessary geometric filter on the normalized cyclic trace. It tests both
diagonal orientations, since the normalization starts with heading north. -/
def checkDiagonalGeometry (W : Nat) (b : List Bool) : Bool :=
  let w := cyclicBits b
  let positions := (List.range b.length).map (wordPos w)
  let v := wordDrift b.length w
  [true, false].any fun a =>
    decide (transverse a v = 0) &&
      positions.all (fun p => positions.all (fun q =>
        decide (transverse a p - transverse a q ≤ (W : Int))))

theorem checkDiagonalGeometry_iff (W : Nat) (b : List Bool) :
    checkDiagonalGeometry W b = true ↔
    ∃ a : Bool, transverse a (wordDrift b.length (cyclicBits b)) = 0 ∧
      ∀ i < b.length, ∀ j < b.length,
        transverse a (wordPos (cyclicBits b) i) -
          transverse a (wordPos (cyclicBits b) j) ≤ (W : Int) := by
  simp only [checkDiagonalGeometry, List.any_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, _, hv, hall⟩
    exact ⟨a, hv, fun i hi j hj => hall _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩⟩
  · rintro ⟨a, hv, hall⟩
    exact ⟨a, by cases a <;> simp, hv,
      fun p hp q hq => by
        obtain ⟨i,hi,heq⟩ := hp
        obtain ⟨j,hj,heq'⟩ := hq
        rw [← heq, ← heq']
        exact hall i hi j hj⟩

def geometricCandidates (W : Nat) : List (List Bool) :=
  (candidates W).filter (checkDiagonalGeometry W)

/-- Under a north-heading normalization, sum or difference of the coordinates
recovers the signed change in the original sum. -/
private theorem normalized_projection (d : Direction) (q : Point) :
    ∃ a : Bool, ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
      ∀ x : Point, transverse a (rotatePoint (inverseRotation d)
          (addPoint (negPoint q) x)) = ε * (weight x - weight q) := by
  cases d
  · refine ⟨true,1,Or.inl rfl, ?_⟩
    intro x
    simp only [transverse, ite_true, inverseRotation, rotatePoint, addPoint, negPoint, weight, Int.one_mul]
    omega
  · refine ⟨false,-1,Or.inr rfl, ?_⟩
    intro x
    simp only [transverse, Bool.false_eq_true, ite_false, inverseRotation, rotatePoint, addPoint, negPoint, weight, Int.neg_mul, Int.one_mul]
    omega
  · refine ⟨true,-1,Or.inr rfl, ?_⟩
    intro x
    simp only [transverse, ite_true, inverseRotation, rotatePoint, addPoint, negPoint, weight, Int.neg_mul, Int.one_mul]
    omega
  · refine ⟨false,1,Or.inl rfl, ?_⟩
    intro x
    simp only [transverse, Bool.false_eq_true, ite_false, inverseRotation, rotatePoint, addPoint, negPoint, weight, Int.one_mul]
    omega

/-- The geometric filter never excludes a cyclic read word of a captured
diagonal translating tail. No assumption about its least period is needed. -/
theorem checkDiagonalGeometry_of_tail {s : State} {t : Nat} {m B : Int}
    {b : List Bool} {W : Nat}
    (hh : HighwayFrom s t b.length (m,-m))
    (hr : ∀ j, readColor s (t+j) = cyclicBits b j)
    (hs : ∀ j, B ≤ weight (run s (t+j)).pos ∧
      weight (run s (t+j)).pos ≤ B + W) :
    checkDiagonalGeometry W b = true := by
  let u := run s t
  let v := normalize u.dir u.pos u
  have hvp : v.pos = (0,0) := by
    change rotatePoint (inverseRotation u.dir) (addPoint (negPoint u.pos) u.pos) = (0,0)
    have h : addPoint (negPoint u.pos) u.pos = (0,0) := by
      apply Prod.ext <;> simp only [addPoint, negPoint] <;> omega
    rw [h, rotatePoint_zero]
  have hvd : v.dir = .north := by
    have h := rotateDir_inverse u.dir .north
    simpa [v, normalize, rotateState, translate] using h
  have hvw : readColor v = cyclicBits b := by
    funext i
    rw [show readColor v i = readColor u i from normalize_readColor _ _ _ _]
    exact (show readColor u i = readColor s (t+i) by simp [u, readColor, run_add]).trans (hr i)
  have hpos (i : Nat) : wordPos (cyclicBits b) i =
      rotatePoint (inverseRotation u.dir) (addPoint (negPoint u.pos) (run s (t+i)).pos) := by
    rw [← hvw, wordPos_reads hvp hvd, show v = normalize u.dir u.pos u by rfl,
      normalize_run]
    simp only [normalize, rotateState, translate, u, run_add]
  obtain ⟨a, ε, he, hap⟩ := normalized_projection u.dir u.pos
  apply (checkDiagonalGeometry_iff W b).2
  refine ⟨a, ?_, ?_⟩
  · unfold wordDrift
    rw [hpos, hap, show (run s (t+b.length)).pos = addPoint (run s t).pos (m,-m)
      from (hh t (Nat.le_refl _)).1]
    have h : weight (addPoint (run s t).pos (m,-m)) - weight u.pos = 0 := by
      change (run s t).pos.1 + m + ((run s t).pos.2 + (-m)) -
        ((run s t).pos.1 + (run s t).pos.2) = 0
      omega
    rw [h, Int.mul_zero]
  · intro i _ j _
    rw [hpos,hpos,hap,hap]
    have hi := hs i
    have hj := hs j
    rcases he with (rfl | rfl) <;> simp only [Int.one_mul, Int.neg_mul] <;> omega

theorem eventual_strip_geometric_word (s : State) (B : Int) (W S : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t : Nat, ∃ m : Int, ∃ b : List Bool, S ≤ t ∧ b ∈ geometricCandidates W ∧
      m ≠ 0 ∧ m.natAbs ≤ driftLimit W ∧ HighwayFrom s t b.length (m,-m) ∧
      ∀ j, readColor s (t+j) = cyclicBits b j := by
  let u := run s S
  have h₀ (n : Nat) : run u n = run s (S+n) := (run_add s S n).symm
  have h₁ (n : Nat) : readColor u n = readColor s (S+n) := by simp only [readColor, h₀]
  obtain ⟨t,m,b,hb,hm,hm',hh,hr⟩ :=
    eventual_strip_finite_word u B W 0 (finiteSupport_run s hf S) (fun n _ => by
      rw [h₀]
      exact hs _ (by omega))
  have hh' : HighwayFrom s (S+t) b.length (m,-m) := by
    intro n hn
    have h := hh (n-S) (by omega)
    rw [h₀,h₀, show S+(n-S+b.length) = n+b.length by omega,
      show S+(n-S) = n by omega] at h
    exact h
  have hr' (j : Nat) : readColor s (S+t+j) = cyclicBits b j := by
    rw [Nat.add_assoc, ← h₁]
    exact hr j
  refine ⟨S+t,m,b,by omega,List.mem_filter.mpr ⟨hb,?_⟩,hm,hm',hh',hr'⟩
  exact checkDiagonalGeometry_of_tail hh' hr' (fun j => hs _ (by omega))

#print axioms checkDiagonalGeometry_iff
#print axioms checkDiagonalGeometry_of_tail
#print axioms eventual_strip_geometric_word

end LangtonsAnt.DiagonalStrip
