import ObliqueOrientation

/-!
# Uniformly short row and column chords iff non-axial translation

A chord may join two very distant times. Only its geometric length
is bounded; no temporal recurrence bound is assumed. Even an arbitrary
finite transient can be included on the geometric side.
-/

namespace LangtonsAnt.Oblique

variable {s : State} {D T : Nat}

def BoundedChords (s : State) := ∃ D, Chords s D

theorem Cone.chords (h : Cone s 0 D) : Chords s D := by
  constructor
  · intro i j he
    by_cases hy : y s i ≤ y s j
    · have hh := h _ _ (seen_at s i) (seen_at s j) ⟨Int.le_of_eq he, hy⟩
      unfold x at he
      unfold y
      simp only [cost, Int.natCast_zero, Int.zero_add, Int.one_mul] at hh
      omega
    · omega
  · intro i j he
    by_cases hx : x s i ≤ x s j
    · have hh := h _ _ (seen_at s i) (seen_at s j) ⟨hx,Int.le_of_eq he⟩
      unfold y at he
      unfold x
      simp only [cost, Int.natCast_zero, Int.zero_add, Int.one_mul] at hh
      omega
    · omega

theorem Chords.unrotate (h : Chords (rotateState .east s) D) : Chords s D := by
  have ha : x (rotateState .east s) = y s := by funext i; unfold x y; rw [rotate_run]; rfl
  have hb : y (rotateState .east s) = fun i => -x s i := by
    funext i; unfold x y; rw [rotate_run]; rfl
  unfold Chords at h
  simp only [ha,hb] at h
  constructor
  · intro i j he
    exact h.2 i j (by omega)
  · intro i j he
    have := h.1 j i he.symm
    omega

theorem extend_fibres (u v : Nat → Int) (D : Nat)
    (h : ∀ i j, u (i+1) = u (j+1) → v (j+1) ≤ v (i+1) + D) :
    ∃ E : Nat, ∀ i j, u i = u j → v j ≤ v i + E := by
  by_cases ha : ∃ i, u (i+1) = u 0
  · obtain ⟨k,hk⟩ := ha
    refine ⟨D + (v (k+1) - v 0).natAbs,?_⟩
    intro i j he
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => have := h k j (hk.trans he); omega
    | succ i =>
      cases j with
      | zero => have := h i k (he.trans hk.symm); omega
      | succ j => have := h i j he; omega
  · refine ⟨D,?_⟩
    intro i j he
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact (ha ⟨j,he.symm⟩).elim
    | succ i =>
      cases j with
      | zero => exact (ha ⟨i,he⟩).elim
      | succ j => exact h i j he

theorem BoundedChords.of_step (h : BoundedChords (step s)) : BoundedChords s := by
  obtain ⟨D,hx,hy⟩ := h
  have hx' (i : Nat) : x s (i+1) = x (step s) i := by
    unfold x
    rw [Nat.add_comm, run_add]
    rfl
  have hy' (i : Nat) : y s (i+1) = y (step s) i := by
    unfold y
    rw [Nat.add_comm, run_add]
    rfl
  obtain ⟨A,ha⟩ := extend_fibres (x s) (y s) D (by simpa only [hx',hy'] using hx)
  obtain ⟨B,hb⟩ := extend_fibres (y s) (x s) D (by simpa only [hx',hy'] using hy)
  exact ⟨A+B,fun i j he => by have := ha i j he; omega,
    fun i j he => by have := hb i j he; omega⟩

theorem BoundedChords.of_suffix (h : BoundedChords (run s T)) : BoundedChords s := by
  induction T with
  | zero => exact h
  | succ T ih => exact ih (BoundedChords.of_step h)

theorem chords_of_narrow (h : Narrow s) : BoundedChords s := by
  obtain ⟨T,W,hs⟩ := h
  exact BoundedChords.of_suffix (T := T) ⟨W,hs.chords⟩

/-- The entire geometric test uses just axis-aligned chords, with no
pre-chosen orientation or slope. -/
theorem chords_iff (hf : FiniteSupport s.board) : BoundedChords s ↔ NonAxialTail s := by
  rw [nonaxial_iff hf]
  constructor
  · rintro ⟨D,h⟩
    rcases h.orientation with h | h
    · exact .inl ⟨0,_,h⟩
    · exact .inr ⟨0,_,h⟩
  · rintro (h | h)
    · exact chords_of_narrow h
    · obtain ⟨D,hD⟩ := chords_of_narrow h
      exact ⟨D,hD.unrotate⟩

def periodCap (r W : Nat) := driftCap r W * columnCap r W

theorem Chords.effective (h : Chords s D) (hf : FiniteSupport s.board) :
    ∃ t P : Nat, ∃ m n : Int, 0 < P ∧ m ≠ 0 ∧ n ≠ 0 ∧
      P ≤ periodCap 0 (chordWidth D) ∧ HighwayFrom s t P (m,n) ∧ readCycle s t P := by
  rcases h.orientation with hl | hr
  · obtain ⟨t,P,m,n,hp,hs,hd,hc,hh,hw⟩ := hl.effective hf
    unfold Opposite at hs
    exact ⟨t,P,m,n,hp,by omega,by omega,Nat.le_trans hc (Nat.mul_le_mul_right _ hd),hh,hw⟩
  · obtain ⟨t,P,m,n,hp,hs,hd,hc,hh,hw⟩ := hr.effective (finiteSupport_rotate hf .east)
    unfold Opposite at hs
    have he := hh.rotate (inverseRotation .east)
    rw [rotateState_inverse] at he
    refine ⟨t,P,-n,m,hp,by omega,by omega,Nat.le_trans hc (Nat.mul_le_mul_right _ hd),he,?_⟩
    intro j
    simpa only [rotate_readColor] using hw j

end LangtonsAnt.Oblique
