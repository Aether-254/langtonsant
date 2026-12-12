import PassageSlabAxes

/-!
# Rigidity for oblique tubes, even without a specified slope

A finite-support trace has a non-axial periodic tail iff it lies in some
bounded-width rational strip with non-axis normal. Equivalently one can
discard the straight line entirely and only bound taxicab distances of
comparable observed pairs in a cone order. It is even enough to verify
such bounds on arbitrarily long individual slab crossings after rotation.
Finite exceptional prefixes can always be absorbed in the constants.
-/
namespace LangtonsAnt.FinitePassage

def ObliqueTube (s : State) : Prop :=
  ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ ∃ M : Nat,
    ∀ n, (linearForm a b (run s n).pos).natAbs ≤ M

/-- A global unsigned transverse oscillation bound for comparable pairs.
For either cone order the displayed weight difference is taxicab distance
whenever the two points are comparable in that order. -/
def ConeBound (s : State) : Prop :=
  ∃ (b : Bool) (H : Nat), ∀ i j, precedes b (run s i).pos (run s j).pos →
    weight (project b (run s j).pos) ≤ weight (project b (run s i).pos) + H

private theorem bounded_prefix (f : Nat → Nat) (N : Nat) : ∃ M, ∀ i < N, f i ≤ M := by
  induction N with
  | zero => exact ⟨0,fun i hi => by omega⟩
  | succ N ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨M + f N,fun i hi => ?_⟩
    by_cases h : i = N
    · rw [h]; omega
    · have := hM i (by omega); omega

theorem bounded_periodic (f : Nat → Nat) {T P : Nat} (hp : 0 < P)
    (hh : ∀ n, T ≤ n → f (n+P) = f n) : ∃ M, ∀ n, f n ≤ M := by
  obtain ⟨M,hM⟩ := bounded_prefix f (T+P)
  refine ⟨M,fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < T+P
    · exact hM n h
    have he := hh (n-P) (by omega)
    rw [show n-P+P=n by omega] at he
    rw [he]
    exact ih (n-P) (by omega)

theorem tube_of_nonaxial {s : State} (h : NonaxialTail s) : ObliqueTube s := by
  obtain ⟨T,P,v,hp,hx,hy,hh⟩ := h
  refine ⟨v.2,-v.1,hy,by omega,?_⟩
  apply bounded_periodic (T := T) (P := P) _ hp
  intro n hn
  rw [(hh n hn).1,linearForm_add]
  have he : linearForm v.2 (-v.1) v = 0 := by
    simp only [linearForm,Int.neg_mul,Int.mul_comm v.2 v.1]
    omega
  rw [he,Int.add_zero]

private theorem cone_form {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (c : Bool) (d e : Int), 0 < d ∧ 0 < e ∧
      ∀ p, (linearForm d e (project c p)).natAbs = (linearForm a b p).natAbs := by
  by_cases h₁ : 0 < a
  · by_cases h₂ : 0 < b
    · exact ⟨false,a,b,h₁,h₂,fun _ => rfl⟩
    · refine ⟨true,-b,a,by omega,h₁,fun p => ?_⟩
      change ((-b)*(-p.2)+a*p.1).natAbs = (a*p.1+b*p.2).natAbs
      rw [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.add_comm]
  · by_cases h₂ : 0 < b
    · refine ⟨true,b,-a,h₂,by omega,fun p => ?_⟩
      have he : linearForm b (-a) (project true p) = -linearForm a b p := by
        change b*(-p.2)+(-a)*p.1 = -(a*p.1+b*p.2)
        rw [Int.neg_mul,Int.mul_neg]
        omega
      rw [he,Int.natAbs_neg]
    · refine ⟨false,-a,-b,by omega,by omega,fun p => ?_⟩
      have he : linearForm (-a) (-b) (project false p) = -linearForm a b p := by
        change (-a)*p.1+(-b)*p.2 = -(a*p.1+b*p.2)
        rw [Int.neg_mul,Int.neg_mul]
        omega
      rw [he,Int.natAbs_neg]

theorem cone_of_tube {s : State} (h : ObliqueTube s) : ConeBound s := by
  obtain ⟨a,b,ha,hb,M,hM⟩ := h
  obtain ⟨c,d,e,hd,he,hform⟩ := cone_form ha hb
  refine ⟨c,2*M,fun i j h => ?_⟩
  let p := project c (run s i).pos
  let q := project c (run s j).pos
  have hp : (linearForm d e p).natAbs ≤ M := by unfold p; rw [hform]; exact hM _
  have hq : (linearForm d e q).natAbs ≤ M := by unfold q; rw [hform]; exact hM _
  have hx : p.1 ≤ q.1 := h.1
  have hy : p.2 ≤ q.2 := h.2
  have ht := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega)
    (show 0 ≤ q.1-p.1 by omega)
  have hu := Int.mul_le_mul_of_nonneg_right (show 1 ≤ e by omega)
    (show 0 ≤ q.2-p.2 by omega)
  rw [Int.one_mul,Int.mul_sub] at ht hu
  change weight q ≤ weight p + ((2*M : Nat) : Int)
  unfold linearForm at hp hq
  unfold weight
  omega

/-- Finite-set escape supplies a cofinal direction; no claim of permanent
retreat from any particular column is needed here. -/
theorem cofinal_direction (s : State) :
    ∃ r : Direction, ∀ X : Int, ∃ N : Nat, X ≤ (run (rotateState r s) N).pos.1 := by
  apply Classical.byContradiction
  intro hn
  have bad (r : Direction) : ∃ X : Int, ∀ n, (run (rotateState r s) n).pos.1 < X := by
    have h : ¬ ∀ X : Int, ∃ N : Nat, X ≤ (run (rotateState r s) N).pos.1 :=
      fun h => hn ⟨r,h⟩
    obtain ⟨X,hX⟩ := Classical.not_forall.mp h
    exact ⟨X,fun n => Int.lt_of_not_ge (fun h => hX ⟨n,h⟩)⟩
  obtain ⟨a,ha⟩ := bad .north
  obtain ⟨b,hb⟩ := bad .east
  obtain ⟨c,hc⟩ := bad .south
  obtain ⟨d,hd⟩ := bad .west
  let M := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  let xs := memoryCoordinates M
  obtain ⟨n,hn⟩ := escapes_finite_set s (xs.flatMap (fun x => xs.map (fun y => (x,y))))
  have h₁ := ha n
  have h₂ := hb n
  have h₃ := hc n
  have h₄ := hd n
  rw [rotate_run] at h₁ h₂ h₃ h₄
  simp only [rotateState,rotatePoint] at h₁ h₂ h₃ h₄
  apply hn
  apply List.mem_flatMap.mpr
  refine ⟨(run s n).pos.1,?_,List.mem_map.mpr ⟨(run s n).pos.2,?_,rfl⟩⟩ <;>
    apply mem_memoryCoordinates <;> dsimp [M] <;> omega

theorem ConeBound.rotate {s : State} (h : ConeBound s) (r : Direction) :
    ConeBound (rotateState r s) := by
  obtain ⟨b,H,hb⟩ := h
  refine ⟨if r.horizontal then !b else b,H,fun i j => ?_⟩
  have h₁ := hb i j
  have h₂ := hb j i
  rw [rotate_run,rotate_run]
  cases r <;> cases b <;>
    simp [Direction.horizontal,rotateState,precedes,project,coneRotation,rotatePoint,weight]
      at h₁ h₂ ⊢ <;> omega

theorem thin_of_cone {s : State} (h : ConeBound s) : RotatedThinSlabs s := by
  obtain ⟨r,hr⟩ := cofinal_direction s
  obtain ⟨b,H,hb⟩ := h.rotate r
  refine ⟨r,H,fun U => ?_⟩
  let A := (rotateState r s).pos.1
  obtain ⟨N,hn⟩ := hr (A + 2*U)
  exact ⟨A,U,N,b,by omega,Int.le_refl _,hn,fun i _ j _ _ _ => hb i j⟩

theorem thin_iff_nonaxial {s : State} (hf : FiniteSupport s.board) :
    RotatedThinSlabs s ↔ NonaxialTail s :=
  ⟨nonaxial_of_thin hf,fun h => thin_of_cone (cone_of_tube (tube_of_nonaxial h))⟩

theorem cone_iff_nonaxial {s : State} (hf : FiniteSupport s.board) :
    ConeBound s ↔ NonaxialTail s :=
  ⟨fun h => nonaxial_of_thin hf (thin_of_cone h),fun h => cone_of_tube (tube_of_nonaxial h)⟩

theorem tube_iff_nonaxial {s : State} (hf : FiniteSupport s.board) :
    ObliqueTube s ↔ NonaxialTail s :=
  ⟨fun h => (cone_iff_nonaxial hf).1 (cone_of_tube h),tube_of_nonaxial⟩

#print axioms tube_of_nonaxial
#print axioms cone_of_tube
#print axioms cofinal_direction
#print axioms ConeBound.rotate
#print axioms thin_iff_nonaxial
#print axioms cone_iff_nonaxial
#print axioms tube_iff_nonaxial
end LangtonsAnt.FinitePassage

