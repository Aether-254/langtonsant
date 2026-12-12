import PassageThinSlabs

/-!
# Arbitrarily long thin slabs exclude axial tails

On any established tail choose a first arrival deep in a sufficiently
wide slab. There is then room and time for H+1 full repetitions before
the observed far-edge hit. Axial drift would supply a comparable pair
of length at least H+1, in either of the two cone orders.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

def NonaxialTail (s : State) : Prop :=
  ∃ (T P : Nat) (v : Point), 0 < P ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ HighwayFrom s T P v

def RotatedThinSlabs (s : State) : Prop := ∃ r : Direction, ThinSlabs (rotateState r s)

theorem Thin.axis_pair {s : State} {A B : Int} {b : Bool} {H N : Nat}
    (h : Thin s A B b H N) {i j : Nat} (hi : i < N) (hj : j < N)
    (hi₁ : A ≤ (run s i).pos.1) (hi₂ : (run s i).pos.1 < B)
    (hj₁ : A ≤ (run s j).pos.1) (hj₂ : (run s j).pos.1 < B) :
    ((run s i).pos.1 = (run s j).pos.1 →
      ((run s j).pos.2 - (run s i).pos.2).natAbs ≤ H) ∧
    ((run s i).pos.2 = (run s j).pos.2 →
      ((run s j).pos.1 - (run s i).pos.1).natAbs ≤ H) := by
  have h₁ := h i hi j hj hi₁ hj₂
  have h₂ := h j hj i hi hj₁ hi₂
  cases b <;> simp [precedes,project,coneRotation,rotatePoint,weight] at h₁ h₂ <;> omega

theorem ThinSlabs.inside {s : State} {H : Nat}
    (h : ∀ U : Nat, ∃ (A : Int) (L N : Nat) (b : Bool), U ≤ L ∧ s.pos.1 ≤ A ∧
      A+2*L ≤ (run s N).pos.1 ∧ Thin s A (A+2*L) b H N) (T k : Nat) :
    ∃ i ≥ T,
      ((run s i).pos.1 = (run s (i+k)).pos.1 →
        ((run s (i+k)).pos.2 - (run s i).pos.2).natAbs ≤ H) ∧
      ((run s i).pos.2 = (run s (i+k)).pos.2 →
        ((run s (i+k)).pos.1 - (run s i).pos.1).natAbs ≤ H) := by
  obtain ⟨A,L,N,b,hL,h₀,he,ht⟩ := h (T+k+1)
  obtain ⟨e,_,hen,hc⟩ := crossing_after (s := s) (X := A + L) (i := 0) (N := N)
    (by omega) (by rw [run_zero]; omega) (by omega)
  let i := e+1
  have hxi : (run s i).pos.1 = A+L := congrArg Prod.fst (crossing_pose hc).1
  have hiN : i ≤ N := by dsimp [i]; omega
  have ht₁ := (run_displacement_bounds s i).2.1
  have ht₂ := (run_displacement_bounds (run s i) (N-i)).2.1
  rw [← run_add,show i+(N-i)=N by omega] at ht₂
  have ht₃ := run_displacement_bounds (run s i) k
  rw [← run_add] at ht₃
  exact ⟨i,by omega,ht.axis_pair (i := i) (j := i+k) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem thin_tail_components {s : State} (h : ThinSlabs s)
    {T P : Nat} {v : Point} (hp : 0 < P) (hh : HighwayFrom s T P v) :
    v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨i,hi,hx,hy⟩ := ThinSlabs.inside hH T (P*(H+1))
  have hv := hh.drift_ne_zero hp
  have htail : HighwayFrom (run s i) 0 P v := by
    intro n _
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact hh _ (by omega)
  have he := (htail.word_blocks (H+1) 0).1
  rw [Nat.add_zero,run_zero,← run_add] at he
  rw [he] at hx hy
  change (run s i).pos.1 = (run s i).pos.1 + ((H+1 : Nat) : Int) * v.1 →
    ((run s i).pos.2 + ((H+1 : Nat) : Int) * v.2 - (run s i).pos.2).natAbs ≤ H at hx
  change (run s i).pos.2 = (run s i).pos.2 + ((H+1 : Nat) : Int) * v.2 →
    ((run s i).pos.1 + ((H+1 : Nat) : Int) * v.1 - (run s i).pos.1).natAbs ≤ H at hy
  have sep (z : Int) (hz : z ≠ 0) (a : Int) :
      H < (a + ((H+1 : Nat) : Int) * z - a).natAbs := by
    rw [show a + ((H+1 : Nat) : Int) * z - a = ((H+1 : Nat) : Int) * z by omega,
      Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (by omega : H < H+1)
      (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz))
  constructor
  · intro hx₀
    have hy₀ : v.2 ≠ 0 := fun e => hv (Prod.ext hx₀ e)
    exact Nat.not_le.mpr (sep _ hy₀ _) (hx (by simp [hx₀]))
  · intro hy₀
    have hx₀ : v.1 ≠ 0 := fun e => hv (Prod.ext e hy₀)
    exact Nat.not_le.mpr (sep _ hx₀ _) (hy (by simp [hy₀]))

theorem nonaxial_of_thin {s : State} (hf : FiniteSupport s.board)
    (h : RotatedThinSlabs s) : NonaxialTail s := by
  obtain ⟨r,ht⟩ := h
  obtain ⟨T,P,v,hp,hh⟩ := periodic_of_thin_slabs (finiteSupport_rotate hf r) ht
  obtain ⟨hx,hy⟩ := thin_tail_components ht hp hh
  have hu := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at hu
  refine ⟨T,P,rotatePoint (inverseRotation r) v,hp,?_,?_,hu⟩ <;>
    cases r <;> simp [rotatePoint,inverseRotation,hx,hy]

#print axioms Thin.axis_pair
#print axioms ThinSlabs.inside
#print axioms thin_tail_components
#print axioms nonaxial_of_thin
end LangtonsAnt.FinitePassage

