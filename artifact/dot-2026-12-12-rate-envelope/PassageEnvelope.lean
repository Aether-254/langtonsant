import PassageDouble

/-!
# A sharper finite escape-rate alternative

At horizon N the bound applies simultaneously to *all* positions already
observed. Its denominator is at least 2L, and also at least 4(L−J−2),
where L = floor(log₂ floor(log₂ N)), J = floor(log₂(floor(log₂ L)+3)).
A violation gives a translating tail whose first full block has already
ended by N, including read-color agreement from the witnessed start.
-/
namespace LangtonsAnt.FinitePassage

def recordCharge (N : Nat) : Nat :=
  max (2*N.log2.log2) (4*depthAt N.log2.log2)

theorem charged_reach {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) :
    recordCharge N * reach s A i ≤ N := by
  unfold recordCharge
  rw [Nat.max_def]
  split
  · exact fourfold_reach h₀ hw hd hi
  · exact double_reach h₀ hw hd hi

theorem charged_trigger {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hi : i≤N) (hfast : N < recordCharge N * reach s A i) :
    ∃ u P : Nat, ∃ v : Point, 0 < P ∧ u+P ≤ N ∧ 0 < v.1 ∧ HighwayFrom s u P v ∧
      ∀ j, readColor s (u+j+P) = readColor s (u+j) := by
  have h : ¬ DistinctThrough s A N :=
    fun hd => Nat.not_le.mpr hfast (charged_reach h₀ hw hd hi)
  unfold DistinctThrough at h
  simp only [Classical.not_forall,Classical.not_not] at h
  obtain ⟨n,hn,X,Y,hx,hxy,hy,H,J,he⟩ := h
  obtain ⟨u,P,hp,hum,hh,hr⟩ := finite_passage_shift (s := s) (N := n)
    (Int.lt_of_lt_of_le h₀ hx) hxy (fun p h => hw p (Int.le_trans hx h)) hy he
  exact ⟨u,P,(Y-X,J-H-(Y-X)),hp,by omega,by dsimp;omega,hh,hr⟩

theorem charged_box_trigger {s : State} {R i N : Nat} (hb : SeedBox s R)
    (hi : i≤N) (hfast : N < recordCharge N * (boxRadius (run s i).pos-R)) :
    Witnessed s N := by
  obtain ⟨r,hr⟩ := direction_of_box (run s i).pos
  have he : reach (rotateState r s) (R+1) i = boxRadius (run s i).pos-R := by
    unfold reach
    rw [rotate_run]
    change ((rotatePoint r (run s i).pos).1 + 1 - (R+1)).toNat = _
    omega
  rw [← he] at hfast
  obtain ⟨u,P,v,hp,ht,_,hh,hc⟩ := charged_trigger (hb.fresh r).1 (hb.fresh r).2 hi hfast
  have hh' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at hh'
  exact ⟨u,P,_,hp,ht,hh'.drift_ne_zero hp,hh',fun j => by
    simpa only [rotate_readColor] using hc j⟩

theorem charged_alternative {s : State} {R : Nat} (hb : SeedBox s R) (N : Nat) :
    Witnessed s N ∨ ∀ i ≤ N, recordCharge N * (boxRadius (run s i).pos-R) ≤ N := by
  by_cases h : Witnessed s N
  · exact Or.inl h
  exact Or.inr (fun _ hi => Nat.le_of_not_lt (fun hf => h (charged_box_trigger hb hi hf)))

theorem nonperiodic_charged {s : State} {R : Nat} (hb : SeedBox s R)
    (h : ¬PeriodicTail s) {N i : Nat} (hi : i≤N) :
    recordCharge N * (boxRadius (run s i).pos-R) ≤ N :=
  Nat.le_of_not_lt (fun hf => h (charged_box_trigger hb hi hf).periodic)

theorem nonperiodic_double {s : State} {R : Nat} (hb : SeedBox s R)
    (h : ¬PeriodicTail s) {N i : Nat} (hi : i≤N) :
    2*N.log2.log2 * (boxRadius (run s i).pos-R) ≤ N :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    (nonperiodic_charged hb h hi)

theorem nonperiodic_fourfold {s : State} {R : Nat} (hb : SeedBox s R)
    (h : ¬PeriodicTail s) {N i : Nat} (hi : i≤N) :
    4*depthAt N.log2.log2 * (boxRadius (run s i).pos-R) ≤ N :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    (nonperiodic_charged hb h hi)

theorem finite_support_charged {s : State} (hf : FiniteSupport s.board)
    (h : ¬PeriodicTail s) :
    ∃ R : Nat, SeedBox s R ∧ ∀ N : Nat, ∀ i ≤ N,
      recordCharge N * (boxRadius (run s i).pos-R) ≤ N := by
  obtain ⟨R,hb⟩ := seed_box hf
  exact ⟨R,hb,fun _ _ hi => nonperiodic_charged hb h hi⟩

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.charged_reach
#print axioms LangtonsAnt.FinitePassage.charged_trigger
#print axioms LangtonsAnt.FinitePassage.charged_box_trigger
#print axioms LangtonsAnt.FinitePassage.charged_alternative
#print axioms LangtonsAnt.FinitePassage.nonperiodic_charged
#print axioms LangtonsAnt.FinitePassage.nonperiodic_double
#print axioms LangtonsAnt.FinitePassage.nonperiodic_fourfold
#print axioms LangtonsAnt.FinitePassage.finite_support_charged
