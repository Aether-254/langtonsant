import TenRosterSound

/-!
Parity sharpening for arbitrary late strip captures. A vertical arrival at
an extremal level must read black. The one-rim theorem of BarrierOdd then
removes *each* vertical rim, including both rims of a misaligned even span.
A successful width-ten roster therefore classifies every capture of span
eleven, without an assumption on the arrival axis.
-/

namespace LangtonsAnt.WidthTen

/-- Number of levels removed from a rim when moving it to a horizontal
arrival axis. This quantity is computed from the original initial state. -/
def axisPenalty (s : State) (h : Int) : Int := if h % 2 = axisParity s then 1 else 0

theorem trim_upper {s : State} (hf : FiniteSupport s.board) (H : Int) (N : Nat)
    (hu : ∀ j, N ≤ j → weight (run s j).pos ≤ H) :
    ∃ M, N ≤ M ∧ ∀ j, M ≤ j → weight (run s j).pos ≤ H - axisPenalty s H := by
  by_cases ha : H % 2 = axisParity s
  · obtain ⟨T,hT⟩ := WhiteBarrier.vertical_top_eventually_absent (finiteSupport_run s hf N)
      (ha.trans (axisParity_run s N).symm) (fun j => by rw [← run_add]; exact hu _ (by omega))
    refine ⟨N+T, by omega, ?_⟩
    intro j hj
    have h := hT (j-N) (by omega)
    rw [← run_add, show N+(j-N)=j by omega] at h
    unfold axisPenalty
    rw [ite_eq_left ha]
    omega
  · exact ⟨N,(Nat.le_refl _),by simpa [axisPenalty, ha] using hu⟩

theorem trim_lower {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hl : ∀ j, N ≤ j → B ≤ weight (run s j).pos) :
    ∃ M, N ≤ M ∧ ∀ j, M ≤ j → B + axisPenalty s B ≤ weight (run s j).pos := by
  have hr : ∀ j, N ≤ j → weight (run (rotateState .south s) j).pos ≤ -B := by
    intro j hj
    rw [rotate_run]
    have h := hl j hj
    simp only [rotateState, rotatePoint, weight] at h ⊢
    omega
  obtain ⟨M,hM,h⟩ := trim_upper (finiteSupport_rotate hf .south) (-B) N hr
  refine ⟨M,hM,?_⟩
  intro j hj
  have hp : axisPenalty (rotateState .south s) (-B) = axisPenalty s B := by
    unfold axisPenalty axisParity
    cases hd : s.dir <;> simp [hd,rotateState,rotatePoint,rotateDir,Direction.horizontal,
      Direction.right,weight] <;> split <;> split <;> omega
  have h' := h j hj
  rw [rotate_run, hp] at h'
  simp only [rotateState,rotatePoint,weight] at h' ⊢
  omega

theorem trim_strip {s : State} (hf : FiniteSupport s.board) (B H : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H) :
    ∃ M, N ≤ M ∧ ∀ j, M ≤ j →
      B + axisPenalty s B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H - axisPenalty s H := by
  obtain ⟨L,hL,l⟩ := trim_lower hf B N (fun j hj => (hs j hj).1)
  obtain ⟨U,hU,u⟩ := trim_upper hf H N (fun j hj => (hs j hj).2)
  exact ⟨max L U, by omega, fun j hj => ⟨l j (by omega), u j (by omega)⟩⟩

theorem trim_odd_strip {s : State} (hf : FiniteSupport s.board)
    (B n : Int) (hn : n % 2 = 0) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+n+1) :
    ∃ D M, N ≤ M ∧ (D = B ∨ D = B+1) ∧ (D+1)%2 = axisParity s ∧
      ∀ j, M ≤ j → D ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ D+n := by
  obtain ⟨M,hM,h⟩ := trim_strip hf B (B+n+1) N hs
  have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  by_cases ha : B % 2 = axisParity s
  · have hu : (B+n+1) % 2 ≠ axisParity s := by omega
    refine ⟨B+1,M,hM,Or.inr rfl,by omega,?_⟩
    intro j hj
    have := h j hj
    simp only [axisPenalty, ite_eq_left ha, ite_eq_right hu] at this
    omega
  · have hu : (B+n+1) % 2 = axisParity s := by omega
    refine ⟨B,M,hM,Or.inl rfl,by omega,?_⟩
    intro j hj
    have := h j hj
    simp only [axisPenalty, ite_eq_right ha, ite_eq_left hu] at this
    omega

/-- This also covers span twelve when its two rims are vertical. -/
theorem standard_of_trimmed {D : Row → Prop} {s : State} (hr : Roster D)
    (hf : FiniteSupport s.board) (B H : Int) (N : Nat)
    (hw : H - axisPenalty s H ≤ B + axisPenalty s B + 10)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  obtain ⟨M,_,h⟩ := trim_strip hf B H N hs
  exact eventual_standard_of_roster hr hf (B + axisPenalty s B) M
    (fun j hj => ⟨(h j hj).1,Int.le_trans (h j hj).2 hw⟩)

theorem standard_of_eleven {D : Row → Prop} {s : State} (hr : Roster D)
    (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+11) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  obtain ⟨b,M,_,_,_,h⟩ := trim_odd_strip hf B 10 (by decide) N
    (fun j hj => by have := hs j hj; omega)
  exact eventual_standard_of_roster hr hf b M h

private theorem tail_minimum (f : Nat → Int) (N : Nat) (L : Int)
    (hl : ∀ i, N ≤ i → L ≤ f i) : ∃ t, N ≤ t ∧ ∀ j, N ≤ j → f t ≤ f j := by
  suffices aux : ∀ m : Nat, ∀ i, N ≤ i → f i ≤ L + m →
      ∃ t, N ≤ t ∧ ∀ j, N ≤ j → f t ≤ f j from
    aux (f N - L).toNat N (Nat.le_refl _) (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi hb
    exact ⟨i, hi, fun j hj => by have := hl j hj; omega⟩
  | succ m ih =>
    intro i hi hb
    by_cases h : ∃ j, N ≤ j ∧ f j < f i
    · obtain ⟨j,hj,hji⟩ := h
      exact ih j hj (by omega)
    · exact ⟨i,hi,fun j hj => Int.not_lt.mp (fun hji => h ⟨j,hj,hji⟩)⟩

/-- A pairwise bound on the late levels is enough; the strip need not be
given, and the first and last visits to its edges need not be known. -/
theorem standard_of_late_diameter {D : Row → Prop} {s : State} (hr : Roster D)
    (hf : FiniteSupport s.board) (N : Nat)
    (hd : ∀ i j, N ≤ i → N ≤ j → weight (run s j).pos ≤ weight (run s i).pos + 11) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  obtain ⟨t,ht,h⟩ := tail_minimum (fun i => weight (run s i).pos) N (weight (run s N).pos - 11)
    (fun i hi => by have := hd i N hi (Nat.le_refl _); omega)
  exact standard_of_eleven hr hf (weight (run s t).pos) N
    (fun j hj => ⟨h j hj,hd t j ht hj⟩)

theorem nonstandard_oscillation {D : Row → Prop} {s : State} (hr : Roster D)
    (hf : FiniteSupport s.board)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v) (N : Nat) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ weight (run s i).pos + 12 ≤ weight (run s j).pos := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply standard_of_late_diameter hr hf N
  intro i j hi hj
  exact Int.not_lt.mp (fun ht => h ⟨i,j,hi,hj,by omega⟩)

#print axioms trim_strip
#print axioms trim_odd_strip
#print axioms standard_of_eleven
#print axioms nonstandard_oscillation

end LangtonsAnt.WidthTen
