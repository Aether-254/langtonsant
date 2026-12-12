import PassageUpperSpeed

/-!
# Record bursts at arbitrary times

An orbit has a translating tail iff it sometimes breaks a directional
record by a fixed positive fraction of elapsed time on arbitrarily long
windows. The waiting time *before* each window costs nothing. There is no
hypothesis that the whole path inside the window is fresh, or that successive
windows share a direction. The nonperiodic case has a uniform estimate
over every starting time and four orientations.
-/
namespace LangtonsAnt.FinitePassage
open DiagonalStrip EastExcursionReplay

/-- One coordinate in a selected cardinal direction. -/
def coord (s : State) (r : Direction) (n : Nat) : Int :=
  (run (rotateState r s) n).pos.1

/-- Positive density of new directional records on some arbitrarily long
windows. Comparing with every earlier position avoids choosing a maximizer.
By unit steps, every intermediate integer record was attained. -/
def RecordBursts (s : State) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∀ U : Nat, ∃ r : Direction, ∃ T n : Nat, U ≤ n ∧
    ∀ i ≤ T, n < D * (coord s r (T+n) - coord s r i).toNat

theorem periodic_unshift {s : State} {T : Nat} (hp : PeriodicTail (run s T)) :
    PeriodicTail s := by
  obtain ⟨t,P,v,hp,hh⟩ := hp
  refine ⟨T+t,P,v,hp,fun n hn => ?_⟩
  have h := hh (n-T) (by omega)
  rw [← run_add, ← run_add, show T+(n-T+P)=n+P by omega,
    show T+(n-T)=n by omega] at h
  exact h

theorem periodic_unrotate {s : State} {r : Direction} (hp : PeriodicTail (rotateState r s)) :
    PeriodicTail s := by
  obtain ⟨t,P,v,hp,hh⟩ := hp
  have h := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at h
  exact ⟨t,P,_,hp,h⟩

/-- Uniform at *every* starting time. The current board, rather than the
initial board, need only be white in the specified forward half-plane. -/
theorem fresh_window_bound {s : State} (h : ¬ PeriodicTail s)
    (D T n : Nat) (A : Int)
    (h₀ : (run s T).pos.1 < A)
    (hw : ∀ p : Point, A ≤ p.1 → (run s T).board p = false) :
    D * ((run s (T+n)).pos.1 + 1 - A).toNat ≤ n + cost (2*D) (2*D) := by
  rw [run_add]
  by_cases hfast : n + cost (2*D) (2*D) < D * reach (run s T) A n
  · obtain ⟨u,P,v,hp,_,_,hp',_⟩ := finite_speed_trigger h₀ hw hfast
    exact (h (periodic_unshift (T := T) ⟨u,P,v,hp,hp'⟩)).elim
  · exact Nat.le_of_not_lt hfast

private theorem prefix_max (s : State) (T : Nat) :
    ∃ i ≤ T, ∀ j ≤ T, (run s j).pos.1 ≤ (run s i).pos.1 := by
  induction T with
  | zero =>
    refine ⟨0,by omega,fun j hj => ?_⟩
    rw [show j = 0 by omega]
    exact Int.le_refl _
  | succ T ih =>
    obtain ⟨i,hi,hm⟩ := ih
    by_cases he : (run s (T+1)).pos.1 ≤ (run s i).pos.1
    · refine ⟨i,by omega,fun j hj => ?_⟩
      by_cases h : j = T+1
      · rwa [h]
      · exact hm j (by omega)
    · refine ⟨T+1,by omega,fun j hj => ?_⟩
      by_cases h : j = T+1
      · rw [h]; exact Int.le_refl _
      · have := hm j (by omega)
        omega

/-- Over every window, record advance in one direction satisfies a uniform
additive bound. The additive term is independent of the window's start. -/
theorem record_window_bound {s : State} (hf : FiniteSupport s.board)
    (h : ¬ PeriodicTail s) (D : Nat) :
    ∃ C : Nat, ∀ T n : Nat, ∃ i ≤ T,
      D * ((run s (T+n)).pos.1 - (run s i).pos.1).toNat ≤ n+C := by
  obtain ⟨A,h₀,hw⟩ := fresh_east_cut hf
  let B := (A-s.pos.1).toNat
  refine ⟨cost (2*D) (2*D) + D*B,fun T n => ?_⟩
  obtain ⟨i,hi,hmax⟩ := prefix_max s T
  let a := max A ((run s i).pos.1+1)
  have hw' : ∀ p : Point, a ≤ p.1 → (run s T).board p = false := by
    have he := west_gap_preserves (X := a) s T (fun j hj => by
      have := hmax j (by omega)
      unfold East a
      omega)
    intro p hp
    rw [← he p hp]
    exact hw p (by dsimp [a] at hp; omega)
  have hb := fresh_window_bound h D T n a (by
    have := hmax T (by omega)
    dsimp [a]
    omega) hw'
  have h0 := hmax 0 (by omega)
  rw [run_zero] at h0
  have hstep : ((run s (T+n)).pos.1-(run s i).pos.1).toNat ≤
      ((run s (T+n)).pos.1+1-a).toNat + B := by
    dsimp [a,B]
    omega
  have hmul := Nat.mul_le_mul_left D hstep
  rw [Nat.mul_add] at hmul
  exact ⟨i,hi,by omega⟩

theorem no_bursts_of_nonperiodic {s : State} (hf : FiniteSupport s.board)
    (h : ¬ PeriodicTail s) : ¬ RecordBursts s := by
  rintro ⟨D,_,hh⟩
  have aux (r : Direction) : ∃ C : Nat, ∀ T n : Nat, ∃ i ≤ T,
      2*D * (coord s r (T+n) - coord s r i).toNat ≤ n+C :=
    record_window_bound (finiteSupport_rotate hf r) (fun hp => h (periodic_unrotate hp)) (2*D)
  obtain ⟨a,ha⟩ := aux .north
  obtain ⟨b,hb⟩ := aux .east
  obtain ⟨c,hc⟩ := aux .south
  obtain ⟨d,hd⟩ := aux .west
  obtain ⟨r,T,n,hn,hfast⟩ := hh (a+b+c+d)
  have fail (C : Nat) (hC : C ≤ n)
      (hh' : ∃ i ≤ T, 2*D * (coord s r (T+n) - coord s r i).toNat ≤ n+C) : False := by
    obtain ⟨i,hi,hstep⟩ := hh'
    rw [Nat.mul_assoc] at hstep
    have := hfast i hi
    omega
  cases r
  · exact fail a (by omega) (ha T n)
  · exact fail b (by omega) (hb T n)
  · exact fail c (by omega) (hc T n)
  · exact fail d (by omega) (hd T n)

private theorem dominant (p : Point) : ∃ r : Direction,
    (driftL1 p : Int) ≤ 2 * (rotatePoint r p).1 := by
  obtain ⟨x,y⟩ := p
  unfold driftL1
  by_cases h : x.natAbs ≤ y.natAbs
  · by_cases hy : 0 ≤ y
    · exact ⟨.east,by simp only [rotatePoint]; omega⟩
    · exact ⟨.west,by simp only [rotatePoint]; omega⟩
  · by_cases hx : 0 ≤ x
    · exact ⟨.north,by simp only [rotatePoint]; omega⟩
    · exact ⟨.south,by simp only [rotatePoint]; omega⟩

theorem bursts_of_positive {s : State} (h : PositiveUpperSpeed s) : RecordBursts s := by
  obtain ⟨D,hD,hs⟩ := h
  refine ⟨4*D,by omega,fun U => ?_⟩
  obtain ⟨n,hn,hfast⟩ := hs (U+4*D*radius s 0)
  obtain ⟨r,hr⟩ := dominant (run s n).pos
  refine ⟨r,0,n,by omega,fun i hi => ?_⟩
  rw [show i=0 by omega,Nat.zero_add]
  have hzero : coord s r 0 ≤ (radius s 0 : Int) := by
    unfold coord radius driftL1
    rw [rotate_run]
    cases r <;> simp only [rotateState,rotatePoint] <;> omega
  have hpos : (radius s n : Int) ≤ 2 * coord s r n := by
    unfold coord
    rw [rotate_run]
    exact hr
  have hbound : radius s n ≤ 2 * (coord s r n - coord s r 0).toNat + 2 * radius s 0 := by
    omega
  have hmul := Nat.mul_le_mul_left D hbound
  rw [Nat.mul_add,Nat.mul_left_comm D 2,Nat.mul_left_comm D 2] at hmul
  rw [Nat.mul_assoc 4 D] at hn ⊢
  omega

theorem bursts_iff_periodic {s : State} (hf : FiniteSupport s.board) :
    RecordBursts s ↔ PeriodicTail s := by
  refine ⟨fun hb => ?_,fun hp => bursts_of_positive (periodic_positive hp)⟩
  exact Classical.byContradiction (fun h => no_bursts_of_nonperiodic hf h hb)

theorem highway_iff_bursts_and_classification :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → RecordBursts s) ∧ ConsistentWordsAreStandard := by
  rw [highwayConjecture_iff_periodicTail_and_consistentWordsAreStandard]
  constructor
  · exact fun h => ⟨fun s hf => (bursts_iff_periodic hf).2 (h.1 s hf),h.2⟩
  · exact fun h => ⟨fun s hf => (bursts_iff_periodic hf).1 (h.1 s hf),h.2⟩

#print axioms fresh_window_bound
#print axioms record_window_bound
#print axioms no_bursts_of_nonperiodic
#print axioms bursts_of_positive
#print axioms bursts_iff_periodic
#print axioms highway_iff_bursts_and_classification
end LangtonsAnt.FinitePassage

