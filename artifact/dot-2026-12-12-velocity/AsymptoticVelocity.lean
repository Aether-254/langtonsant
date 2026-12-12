import PassageUpperSpeed

/-!
Every finite-support ant has a unique asymptotic vector velocity, and it
is rational (possibly zero). This is a consequence of the positive upper
speed theorem and does not assert that the velocity is nonzero.
-/
namespace LangtonsAnt.FinitePassage

def residual (s : State) (v : Point) (p n : Nat) : Point :=
  let q := (run s n).pos
  ((p:Int)*q.1-(n:Int)*v.1, (p:Int)*q.2-(n:Int)*v.2)

def asymptoticVelocity (s : State) (v : Point) (p : Nat) : Prop :=
  0 < p ∧ ∀ D : Nat, ∃ U : Nat, ∀ n ≥ U, D * driftL1 (residual s v p n) ≤ n

private theorem bounded_prefix (f : Nat → Nat) (N : Nat) :
    ∃ C, ∀ n < N, f n ≤ C := by
  induction N with
  | zero => exact ⟨0,fun _ hn => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C+f k,fun n hn => ?_⟩
    by_cases h : n < k
    · have := hC n h
      omega
    · have e : n = k := by omega
      simp [e]

theorem residual_periodic {s : State} {v : Point} {T p n : Nat}
    (h : HighwayFrom s T p v) (hn : T ≤ n) :
    residual s v p (n+p) = residual s v p n := by
  unfold residual
  rw [(h n hn).1]
  apply Prod.ext <;> simp [Int.mul_add, Int.add_mul] <;> omega

theorem periodic_residual_bounded {s : State} {v : Point} {T p : Nat}
    (hp : 0 < p) (h : HighwayFrom s T p v) :
    ∃ C, ∀ n, driftL1 (residual s v p n) ≤ C := by
  obtain ⟨C,hC⟩ := bounded_prefix (fun n => driftL1 (residual s v p n)) (T+p)
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < T+p
    · exact hC _ hn
    · have e : n-p+p = n := by omega
      have hb := ih (n-p) (by omega)
      rw [← e,residual_periodic h (show T ≤ n-p by omega)]
      exact hb

theorem periodic_asymptoticVelocity {s : State} {v : Point} {T p : Nat}
    (hp : 0 < p) (h : HighwayFrom s T p v) : asymptoticVelocity s v p := by
  obtain ⟨C,hC⟩ := periodic_residual_bounded hp h
  refine ⟨hp,fun D => ⟨D*C,fun n hn => ?_⟩⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (hC n)) hn

theorem zero_velocity_iff_nonperiodic {s : State} (hf : FiniteSupport s.board) :
    asymptoticVelocity s (0,0) 1 ↔ ¬ PeriodicTail s := by
  have h (n : Nat) : driftL1 (residual s (0,0) 1 n) = radius s n := by
    simp [residual,radius]
  have h₀ : asymptoticVelocity s (0,0) 1 ↔ SublinearRadius s := by
    simp [asymptoticVelocity,SublinearRadius,h]
  exact h₀.trans (sublinear_iff_nonperiodic hf)

theorem asymptoticVelocity_exists {s : State} (hf : FiniteSupport s.board) :
    ∃ v : Point, ∃ p : Nat, asymptoticVelocity s v p := by
  by_cases h : PeriodicTail s
  · obtain ⟨T,p,v,hp,hp'⟩ := h
    exact ⟨v,p,periodic_asymptoticVelocity hp hp'⟩
  · exact ⟨(0,0),1,(zero_velocity_iff_nonperiodic hf).2 h⟩

private theorem compare_coordinate (p q : Nat) (a b x : Int) (n : Nat)
    (hn : 0 < n)
    (ha : (p+q+1)*((p:Int)*x-(n:Int)*a).natAbs ≤ n)
    (hb : (p+q+1)*((q:Int)*x-(n:Int)*b).natAbs ≤ n) :
    (q:Int)*a = (p:Int)*b := by
  let c := (q:Int)*a - (p:Int)*b
  let u := (p:Int)*x - (n:Int)*a
  let v := (q:Int)*x - (n:Int)*b
  have he : (n:Int)*c = (p:Int)*v - (q:Int)*u := by
    dsimp [c,u,v]
    simp only [Int.mul_sub,Int.mul_left_comm]
    omega
  have hdist : n*c.natAbs ≤ p*v.natAbs+q*u.natAbs := by
    have h := Int.natAbs_sub_le ((p:Int)*v) ((q:Int)*u)
    rw [← he] at h
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  have hm := Nat.mul_le_mul_left (p+q+1) hdist
  change (p+q+1)*u.natAbs ≤ n at ha
  change (p+q+1)*v.natAbs ≤ n at hb
  let D := p+q+1
  have hsum : D*(p*v.natAbs+q*u.natAbs) ≤ (p+q)*n := by
    calc
      D*(p*v.natAbs+q*u.natAbs) = p*(D*v.natAbs) + q*(D*u.natAbs) := by
        rw [Nat.mul_add,Nat.mul_left_comm D p,Nat.mul_left_comm D q]
      _ ≤ p*n+q*n := Nat.add_le_add (Nat.mul_le_mul_left p hb) (Nat.mul_le_mul_left q ha)
      _ = (p+q)*n := (Nat.add_mul p q n).symm
  have hres : D*(n*c.natAbs) ≤ (p+q)*n := Nat.le_trans hm hsum
  rw [Nat.mul_left_comm D n, Nat.mul_comm (p+q) n] at hres
  have hf := Nat.le_of_mul_le_mul_left hres hn
  have hz : c.natAbs = 0 := by
    by_cases he : c.natAbs = 0
    · exact he
    have h' := Nat.mul_le_mul_left D (show 1 ≤ c.natAbs by omega)
    dsimp [D] at *
    omega
  exact Int.sub_eq_zero.mp (by simpa [Int.natAbs_eq_zero] using hz)

/-- Uniqueness up to the usual equality of fractions (cross multiplication).
It applies to any board when both proposed limits exist. -/
theorem asymptoticVelocity_unique {s : State} {v w : Point} {p q : Nat}
    (h : asymptoticVelocity s v p) (g : asymptoticVelocity s w q) :
    scalePoint v (q:Int) = scalePoint w (p:Int) := by
  obtain ⟨U,hU⟩ := h.2 (p+q+1)
  obtain ⟨V,hV⟩ := g.2 (p+q+1)
  let n := U+V+1
  have h' := hU n (by dsimp [n]; omega)
  have g' := hV n (by dsimp [n]; omega)
  have hn : 0 < n := by dsimp [n]; omega
  have hx (a b : Nat) (h : (p+q+1)*(a+b) ≤ n) :
      (p+q+1)*a ≤ n ∧ (p+q+1)*b ≤ n := by
    rw [Nat.mul_add] at h
    omega
  simp only [driftL1,residual] at h' g'
  have hm := hx _ _ h'
  have hq := hx _ _ g'
  exact Prod.ext (compare_coordinate p q _ _ _ _ hn hm.1 hq.1)
    (compare_coordinate p q _ _ _ _ hn hm.2 hq.2)

theorem velocity_nonzero_iff_periodic {s : State} {v : Point} {p : Nat}
    (hf : FiniteSupport s.board) (h : asymptoticVelocity s v p) :
    v ≠ (0,0) ↔ PeriodicTail s := by
  constructor
  · intro hv
    apply Classical.byContradiction
    intro hn
    have hz := (zero_velocity_iff_nonperiodic hf).2 hn
    have he := asymptoticVelocity_unique h hz
    apply hv
    apply Prod.ext
    · simpa [scalePoint] using congrArg Prod.fst he
    · simpa [scalePoint] using congrArg Prod.snd he
  · rintro ⟨T,q,w,hq,hw⟩ hv
    subst v
    have he := asymptoticVelocity_unique h (periodic_asymptoticVelocity hq hw)
    have hp : (p:Int) ≠ 0 := by have := h.1; omega
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [scalePoint,Int.mul_zero] at hx hy
    have hx' := (Int.mul_eq_zero.mp hx.symm).resolve_left hp
    have hy' := (Int.mul_eq_zero.mp hy.symm).resolve_left hp
    exact hw.drift_ne_zero hq (Prod.ext hx' hy')

#print axioms periodic_residual_bounded
#print axioms zero_velocity_iff_nonperiodic
#print axioms asymptoticVelocity_exists
#print axioms asymptoticVelocity_unique
#print axioms velocity_nonzero_iff_periodic

end LangtonsAnt.FinitePassage
