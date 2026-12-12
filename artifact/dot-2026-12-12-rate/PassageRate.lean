import PassageSlack

/-!
# Universal log-log escape rate alternative

For a finite board, either a translating tail has been witnessed by N or
every point visited by N is at most 6N/log₂log₂N beyond the initial box.
The statements use exact integer arithmetic and make sense even for N = 0.
Neither diagonal confinement nor positive speed is assumed.
-/
namespace LangtonsAnt.FinitePassage

/-- L-infinity radius of a point. -/
def boxRadius (p : Point) : Nat := max p.1.natAbs p.2.natAbs

/-- A budget R for the initial head and all initially black cells. -/
def SeedBox (s : State) (R : Nat) : Prop :=
  boxRadius s.pos ≤ R ∧ ∀ p : Point, s.board p = true → boxRadius p ≤ R

theorem seed_box {s : State} (hf : FiniteSupport s.board) : ∃ R, SeedBox s R := by
  obtain ⟨cells,hc⟩ := hf
  have cover (xs : List Point) : ∃ R, ∀ p ∈ xs, boxRadius p ≤ R := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons p xs ih =>
      obtain ⟨R,hr⟩ := ih
      refine ⟨max R (boxRadius p),fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h
      · omega
      · have := hr q h;omega
  obtain ⟨R,hr⟩ := cover (s.pos :: cells)
  exact ⟨R,hr _ (by simp),fun p hp => hr p (List.mem_cons_of_mem _ (hc p hp))⟩

theorem SeedBox.fresh {s : State} {R : Nat} (h : SeedBox s R) (r : Direction) :
    (rotateState r s).pos.1 < (R : Int)+1 ∧ ∀ p : Point,
      (R : Int)+1 ≤ p.1 → (rotateState r s).board p = false := by
  constructor
  · have h₀ := h.1
    unfold boxRadius at h₀
    cases r <;> simp only [rotateState,rotatePoint] <;> omega
  · intro p hp
    by_cases he : s.board (rotatePoint (inverseRotation r) p) = true
    · have hb := h.2 _ he
      unfold boxRadius at hb
      cases r <;> simp only [inverseRotation,rotatePoint] at hb <;> omega
    · exact Bool.eq_false_iff.mpr he

theorem direction_of_box (p : Point) :
    ∃ r : Direction, (rotatePoint r p).1 = (boxRadius p : Int) := by
  unfold boxRadius
  by_cases hx : p.2.natAbs ≤ p.1.natAbs
  · by_cases hs : 0 ≤ p.1
    · exact ⟨.north,by simp only [rotatePoint];omega⟩
    · exact ⟨.south,by simp only [rotatePoint];omega⟩
  · by_cases hs : 0 ≤ p.2
    · exact ⟨.east,by simp only [rotatePoint];omega⟩
    · exact ⟨.west,by simp only [rotatePoint];omega⟩

/-- A certificate whose first full translating block ends by N. -/
def Witnessed (s : State) (N : Nat) : Prop :=
  ∃ u P : Nat, ∃ v : Point, 0 < P ∧ u+P ≤ N ∧ v ≠ (0,0) ∧ HighwayFrom s u P v ∧
    ∀ j, readColor s (u+j+P) = readColor s (u+j)

theorem Witnessed.periodic {s : State} {N : Nat} (h : Witnessed s N) : PeriodicTail s := by
  obtain ⟨u,P,v,hp,_,_,hh,_⟩ := h
  exact ⟨u,P,v,hp,hh⟩

theorem loglog_trigger {s : State} {A : Int} {N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hfast : 6*N < N.log2.log2 * reach s A N) : Witnessed s N := by
  have hz : 0 < N.log2.log2 := by
    by_cases h : N.log2.log2 = 0
    · simp [h] at hfast
    · omega
  let k := (N.log2.log2+1)/2
  have hs : slack k ≤ N := scale_fits hz
  have hm := Nat.mul_le_mul_right (reach s A N) (show N.log2.log2 ≤ 2*k by dsimp [k];omega)
  rw [Nat.mul_assoc] at hm
  obtain ⟨u,P,v,hp,ht,hv,hh,hr⟩ := catalogue_trigger (k := k) (N := N) h₀ hw (by omega)
  exact ⟨u,P,v,hp,ht,hh.drift_ne_zero hp,hh,hr⟩

theorem rate_trigger {s : State} {R N : Nat} (hb : SeedBox s R)
    (hfast : 6*N < N.log2.log2 * (boxRadius (run s N).pos - R)) : Witnessed s N := by
  obtain ⟨r,hr⟩ := direction_of_box (run s N).pos
  have he : reach (rotateState r s) (R+1) N = boxRadius (run s N).pos-R := by
    unfold reach
    rw [rotate_run]
    change ((rotatePoint r (run s N).pos).1 + 1 - (R+1)).toNat = _
    omega
  rw [← he] at hfast
  obtain ⟨u,P,v,hp,ht,_,hh,hc⟩ := loglog_trigger (hb.fresh r).1 (hb.fresh r).2 hfast
  have hh' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at hh'
  exact ⟨u,P,_,hp,ht,hh'.drift_ne_zero hp,hh',fun j => by
    simpa only [rotate_readColor] using hc j⟩

/-- Aperiodic runs never outrun this explicit envelope. -/
theorem nonperiodic_rate {s : State} {R : Nat} (hb : SeedBox s R) (h : ¬ PeriodicTail s)
    (N : Nat) : N.log2.log2 * (boxRadius (run s N).pos - R) ≤ 6*N :=
  Nat.le_of_not_lt (fun hf => h (rate_trigger hb hf).periodic)

/-- The envelope holds simultaneously for all positions up to N;
the logarithm is evaluated at the horizon N, not the earlier time i. -/
theorem nonperiodic_records {s : State} {R : Nat} (hb : SeedBox s R) (h : ¬ PeriodicTail s)
    {i N : Nat} (hi : i ≤ N) : N.log2.log2 * (boxRadius (run s i).pos - R) ≤ 6*N := by
  obtain ⟨r,hr⟩ := direction_of_box (run s i).pos
  have he : reach (rotateState r s) (R+1) i = boxRadius (run s i).pos-R := by
    unfold reach
    rw [rotate_run]
    change ((rotatePoint r (run s i).pos).1 + 1 - (R+1)).toNat = _
    omega
  rw [← he]
  obtain ⟨h₀,hw⟩ := hb.fresh r
  refine loglog_reach h₀ hw ?_ hi
  intro n _ X Y hx hxy hy H J hk
  obtain ⟨u,P,hp,_,hh,_⟩ := finite_passage_shift (s := rotateState r s) (N := n)
    (Int.lt_of_lt_of_le h₀ hx) hxy (fun p h => hw p (Int.le_trans hx h)) hy hk
  have hh' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at hh'
  exact h ⟨u,P,_,hp,hh'⟩

theorem finite_support_rate {s : State} (hf : FiniteSupport s.board) (h : ¬ PeriodicTail s) :
    ∃ R : Nat, ∀ N : Nat, ∀ i ≤ N, N.log2.log2 * (boxRadius (run s i).pos - R) ≤ 6*N := by
  obtain ⟨R,hb⟩ := seed_box hf
  exact ⟨R,fun _ _ hi => nonperiodic_records hb h hi⟩

end LangtonsAnt.FinitePassage
