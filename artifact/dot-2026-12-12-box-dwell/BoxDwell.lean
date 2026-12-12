import DwellGrowth

namespace LangtonsAnt.S120.Dwell

def inBox (o : Point) (R : Nat) (p : Point) : Prop :=
  o.1-R ≤ p.1 ∧ p.1 ≤ o.1+R ∧ o.2-R ≤ p.2 ∧ p.2 ≤ o.2+R

/-- Radius-R square confinement converts to a span-4R strip with
2R+1 columns. No finite-support or recurrence assumption is needed. -/
theorem square_dwell {s : State} {o : Point} {R N : Nat}
    (hb : ∀ i≤N, inBox o R (run s i).pos) : N ≤ cap (2*R) (2*R+1) := by
  have hh (i : Nat) (hi : i≤N) := hb i hi
  have hd : N ≤ cap ((4*R+1)/2) (2*R+1) := by
    apply rectangle_dwell (s:=s) (B:=weight o-2*(R:Int)) (X:=o.1-R)
    · intro i hi
      have h := hh i hi
      unfold inBox at h
      unfold weight at ⊢
      omega
    · intro i hi
      have h := hh i (by omega)
      unfold inBox at h
      omega
  rwa [show (4*R+1)/2=2*R by omega] at hd

theorem square_dwell_growth {s : State} {o : Point} {R N : Nat}
    (hb : ∀ i≤N, inBox o R (run s i).pos) :
    5*(N*6^(2*R)) ≤ 48*((4*R+8)*11^(2*R)) := by
  have h := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right (6^(2*R)) (square_dwell hb))
  have hg := cap_growth (2*R) (2*R+1)
  have hk : cap (2*R) (2*R+1)*6^(2*R) ≤
        (cap (2*R) (2*R+1)+(2*(2*R+1)+13)*(2*R))*6^(2*R) :=
    Nat.mul_le_mul_right _ (by omega)
  have hkg := Nat.mul_le_mul_left 5 hk
  rw [show 2*(2*R+1)+6=4*R+8 by omega] at hg
  omega

private theorem polynomial_factor (R : Nat) : 48*(4*R+8) ≤ 5*2^(R+7) := by
  have h : R+2≤2^(R+1) := by
    induction R with
    | zero => decide
    | succ R ih =>
      rw [show R+1+1=R+1+1 by rfl,Nat.pow_succ]
      omega
  have hm := Nat.mul_le_mul_left 192 h
  rw [Nat.pow_add 2 R 1] at hm
  rw [Nat.pow_add 2 R 7]
  omega

/-- Conservative transparent exponential form: an arbitrary ant must
increase its visited radius at least logarithmically in elapsed time. -/
theorem square_dwell_base_two {s : State} {o : Point} {R N : Nat}
    (hb : ∀ i≤N, inBox o R (run s i).pos) :
    N ≤ 2^(3*R+7) := by
  have ha := square_dwell_growth hb
  have hw : 48*((4*R+8)*11^(2*R)) ≤ (5*2^(3*R+7))*6^(2*R) := calc
    48*((4*R+8)*11^(2*R)) = (48*(4*R+8))*11^(2*R) := by rw [Nat.mul_assoc]
    _ ≤ (5*2^(R+7))*12^(2*R) :=
      Nat.mul_le_mul (polynomial_factor R) (Nat.pow_le_pow_left (by decide) _)
    _ = (5*2^(3*R+7))*6^(2*R) := by
      rw [show (12:Nat)=2*6 by decide,Nat.mul_pow,←Nat.mul_assoc,
        Nat.mul_assoc 5,←Nat.pow_add,show R+7+2*R=3*R+7 by omega]
  have hb' : (5*N)*6^(2*R) ≤ (5*2^(3*R+7))*6^(2*R) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans ha hw
  have hc := Nat.le_of_mul_le_mul_right hb' (Nat.pow_pos (by decide))
  omega

/-- Every time window, on any board, exits every radius-R square by
the stated deadline. The square need not be centered at the head. -/
theorem square_exit (s : State) (o : Point) (R A : Nat) :
    ∃ i≤2^(3*R+7)+1, ¬inBox o R (run s (A+i)).pos := by
  apply Classical.byContradiction
  intro h
  have hc (i : Nat) (hi : i≤2^(3*R+7)+1) :
      inBox o R (run (run s A) i).pos := by
    rw [←run_add]
    exact Classical.byContradiction (fun hi' => h ⟨i,hi,hi'⟩)
  exact (Nat.not_succ_le_self _) (square_dwell_base_two hc)


/-- A simpler radius-dependent bound retaining the polynomial factor. -/
theorem square_dwell_four_power {s : State} {o : Point} {R N : Nat}
    (hb : ∀ i≤N, inBox o R (run s i).pos) :
    N ≤ 40*(R+2)*4^R := by
  have ha := square_dwell_growth hb
  have ht : 48*((4*R+8)*11^(2*R)) ≤ (5*(40*(R+2)*4^R))*6^(2*R) := calc
    48*((4*R+8)*11^(2*R)) = (48*(4*R+8))*11^(2*R) := by rw [Nat.mul_assoc]
    _ ≤ (5*(40*(R+2)))*12^(2*R) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by decide) _)
    _ = (5*(40*(R+2)*4^R))*6^(2*R) := by
      rw [show (12:Nat)=2*6 by decide,Nat.mul_pow,←Nat.mul_assoc,Nat.pow_mul]
      simp only [show (2:Nat)^2=4 by decide,Nat.mul_assoc]
  have hle : (5*N)*6^(2*R) ≤ (5*(40*(R+2)*4^R))*6^(2*R) := by
    rw [Nat.mul_assoc 5 N]
    exact Nat.le_trans ha ht
  have := Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by decide))
  omega

#print axioms square_dwell_four_power
#print axioms square_dwell_growth
#print axioms square_dwell_base_two
#print axioms square_exit

end LangtonsAnt.S120.Dwell
