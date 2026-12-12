import PassageSpeedTrigger
import BallisticGeneral

/-!
# Positive upper speed is equivalent to a periodic tail

Here the speed test only asks for arbitrarily late single observations at
positive distance/time ratio. There is no lower bound at other times, no
specified direction, and no control of backtracking. The higher-level
periodic-word classification remains a separate question.
-/
namespace LangtonsAnt.FinitePassage

open DiagonalStrip

/-- L¹ distance from the coordinate origin. Changing a fixed starting
offset does not affect whether the upper speed is positive. -/
def radius (s : State) (n : Nat) : Nat := driftL1 (run s n).pos

/-- An integer encoding of limsup radius(s,n)/n > 0. -/
def PositiveUpperSpeed (s : State) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∀ U : Nat, ∃ n ≥ U, n < D * radius s n

/-- Integer encoding of radius(s,n) = o(n). -/
def SublinearRadius (s : State) : Prop :=
  ∀ D : Nat, ∃ U : Nat, ∀ n ≥ U, D * radius s n ≤ n

/-- A periodic orbit with nonzero drift passes the single-observation
speed test, with no restriction on the initial board. -/
theorem periodic_positive {s : State} (h : PeriodicTail s) : PositiveUpperSpeed s := by
  obtain ⟨T,P,v,hP,hh⟩ := h
  have hv := hh.drift_ne_zero hP
  have hr : ∃ r : Direction, 1 ≤ (rotatePoint r v).1 := by
    obtain ⟨x,y⟩ := v
    by_cases hx : 0 < x
    · exact ⟨.north,hx⟩
    by_cases hx' : x < 0
    · exact ⟨.south,show 1 ≤ -x by omega⟩
    by_cases hy : 0 < y
    · exact ⟨.east,hy⟩
    · have : y ≠ 0 := fun h => hv (Prod.ext (by simp; omega) h)
      exact ⟨.west,show 1 ≤ -y by omega⟩
  obtain ⟨r,hr⟩ := hr
  let f := fun n => (run (rotateState r s) n).pos.1
  have hf (n : Nat) : f n ≤ (radius s n : Int) ∧ -f n ≤ (radius s n : Int) := by
    unfold f radius driftL1
    rw [rotate_run]
    cases r <;> simp only [rotateState,rotatePoint] <;> omega
  have grow (k : Nat) : f T + k ≤ f (T + P*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc := congrArg Prod.fst ((hh.rotate r) (T+P*k) (by omega)).1
      change f (T+P*k+P) = f (T+P*k)+(rotatePoint r v).1 at hc
      rw [Nat.mul_succ, ← Nat.add_assoc]
      omega
  refine ⟨2*P,by omega,?_⟩
  intro U
  let k := T + U + 2 * radius s T + 1
  let n := T + P*k
  have hk : T + 2 * radius s T < k := by dsimp [k]; omega
  have huk : U ≤ k := by dsimp [k]; omega
  have hkn : k ≤ radius s n + radius s T := by
    have := grow k
    have h1 := (hf n).1
    have h2 := (hf T).2
    dsimp [n] at *
    omega
  have ht : T ≤ P*T := Nat.le_mul_of_pos_left _ hP
  have hl : k ≤ P*k := Nat.le_mul_of_pos_left _ hP
  have hs := Nat.mul_lt_mul_of_pos_left (show T+k < 2*radius s n by omega) hP
  rw [Nat.mul_add,Nat.mul_left_comm P 2] at hs
  refine ⟨n,by dsimp [n]; omega,?_⟩
  rw [Nat.mul_assoc]
  change T+P*k < _
  omega

/-- A nonperiodic run has sublinear positive x coordinate if a single
fresh east half-plane is available, even with arbitrary west-side data. -/
theorem sublinear_east {s : State} {A : Int}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (h : ¬ PeriodicTail s) (D : Nat) :
    ∃ U : Nat, ∀ n ≥ U, D * (run s n).pos.1.toNat ≤ n := by
  let C := cost (2*(2*D)) (2*(2*D))
  refine ⟨C + 2*D*A.toNat,?_⟩
  intro n hn
  have hb : 2*D * reach s A n ≤ n+C := by
    by_cases he : 2*D * reach s A n ≤ n+C
    · exact he
    · have hfast : n+C < 2*D * reach s A n := by omega
      obtain ⟨u,P,v,hp,_,_,hp',_⟩ := finite_speed_trigger (D := 2*D) h₀ hw hfast
      exact (h ⟨u,P,v,hp,hp'⟩).elim
  have hreach : (run s n).pos.1.toNat ≤ reach s A n + A.toNat := by
    unfold reach
    omega
  have hmul := Nat.mul_le_mul_left (2*D) hreach
  rw [Nat.mul_add,Nat.mul_assoc 2 D _] at hmul
  omega

/-- Coordinate-free consequence: for finite support, failure of eventual
translation forces *all* radial speeds to vanish, not just their liminf. -/
theorem sublinear_of_nonperiodic {s : State} (hf : FiniteSupport s.board)
    (h : ¬ PeriodicTail s) : SublinearRadius s := by
  intro D
  have dir (r : Direction) : ∃ U, ∀ n ≥ U,
      2*D * (rotatePoint r (run s n).pos).1.toNat ≤ n := by
    have hnp : ¬ PeriodicTail (rotateState r s) := by
      rintro ⟨T,P,v,hp,hh⟩
      have hh' := hh.rotate (inverseRotation r)
      rw [rotateState_inverse] at hh'
      exact h ⟨T,P,_,hp,hh'⟩
    obtain ⟨A,h₀,hw⟩ := fresh_east_cut (finiteSupport_rotate hf r)
    obtain ⟨U,hu⟩ := sublinear_east h₀ hw hnp (2*D)
    refine ⟨U,fun n hn => ?_⟩
    have := hu n hn
    rw [rotate_run] at this
    exact this
  obtain ⟨a,ha⟩ := dir .north
  obtain ⟨b,hb⟩ := dir .south
  obtain ⟨c,hc⟩ := dir .east
  obtain ⟨d,hd⟩ := dir .west
  refine ⟨a+b+c+d,fun n hn => ?_⟩
  have aux (x : Int) (h1 : 2*D*x.toNat ≤ n) (h2 : 2*D*(-x).toNat ≤ n) :
      2*(D*x.natAbs) ≤ n := by
    rw [← Nat.mul_assoc]
    by_cases hx : 0 ≤ x
    · rwa [show x.natAbs=x.toNat by omega]
    · rwa [show x.natAbs=(-x).toNat by omega]
  have hx := aux (run s n).pos.1 (ha n (by omega)) (hb n (by omega))
  have hy := aux (run s n).pos.2 (hc n (by omega)) (hd n (by omega))
  unfold radius driftL1
  rw [Nat.mul_add]
  omega

theorem positive_iff_periodic {s : State} (hf : FiniteSupport s.board) :
    PositiveUpperSpeed s ↔ PeriodicTail s := by
  refine ⟨?_,periodic_positive⟩
  rintro ⟨D,_,hD⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨U,hu⟩ := sublinear_of_nonperiodic hf hn D
  obtain ⟨n,hn,hfast⟩ := hD U
  exact Nat.not_le.mpr hfast (hu n hn)

theorem sublinear_iff_nonperiodic {s : State} (hf : FiniteSupport s.board) :
    SublinearRadius s ↔ ¬ PeriodicTail s := by
  refine ⟨?_,sublinear_of_nonperiodic hf⟩
  intro hs hp
  obtain ⟨D,_,hD⟩ := periodic_positive hp
  obtain ⟨U,hu⟩ := hs D
  obtain ⟨n,hn,hfast⟩ := hD U
  exact Nat.not_le.mpr hfast (hu n hn)

/-- Positive upper speed promotes to uniform ballisticity for this ant.
This does not assert positive upper speed of all finite-support runs. -/
theorem positive_iff_ballistic {s : State} (hf : FiniteSupport s.board) :
    PositiveUpperSpeed s ↔ Ballistic s := by
  rw [positive_iff_periodic hf, ballistic_iff_periodicTail hf]

/-- The two obligations on the right are still open. -/
theorem highway_iff_positive_and_classification :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → PositiveUpperSpeed s) ∧
      ConsistentWordsAreStandard := by
  rw [highwayConjecture_iff_periodicTail_and_consistentWordsAreStandard]
  constructor
  · exact fun h => ⟨fun s hf => (positive_iff_periodic hf).2 (h.1 s hf),h.2⟩
  · exact fun h => ⟨fun s hf => (positive_iff_periodic hf).1 (h.1 s hf),h.2⟩

#print axioms periodic_positive
#print axioms sublinear_east
#print axioms sublinear_of_nonperiodic
#print axioms positive_iff_periodic
#print axioms sublinear_iff_nonperiodic
#print axioms positive_iff_ballistic
#print axioms highway_iff_positive_and_classification
end LangtonsAnt.FinitePassage

