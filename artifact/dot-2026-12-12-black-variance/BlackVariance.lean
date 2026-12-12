import SquareMoment

namespace LangtonsAnt.BlackMoment

/-- Population squared times variance, with no division. -/
def varianceNumerator (s : FiniteState) (f : Point→Int) (n : Nat) : Int :=
  count s n*moment s (square f) n-(moment s f n)^2

private theorem variance_poly (L g d M D Q A C k : Int) :
    2*(L+k*g)*(6*Q+6*k*A+3*k*(k-1)*C+2*k*(k-1)*(k-2)*g*d^2)-
      3*(2*M+2*k*D+k*(k-1)*g*d)^2 =
      d^2*g^2*k^4+(4*L*d^2*g+6*C*g-12*D*d*g-6*d^2*g^2)*k^3+
      (12*A*g+6*L*C-12*L*d^2*g-6*C*g-12*D^2+12*D*d*g-12*M*d*g+5*d^2*g^2)*k^2+
      (12*A*L-6*L*C+8*L*d^2*g-24*D*M+12*M*d*g+12*Q*g)*k+
      (12*L*Q-12*M^2) := by
  grind

/-- On a fixed period phase, twelve times the variance numerator is
a quartic with leading coefficient g² times the squared displacement
in the chosen coordinate. -/
theorem scaled_variance_quartic {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    let g := wordGrowthInt P (fun i => readColor s.toState (T+i))
    ∃ a b c e : Int, ∀ k : Nat,
      12*varianceNumerator s f (t+k*P) =
        (f v)^2*g^2*(k:Int)^4 + a*(k:Int)^3 + b*(k:Int)^2 + c*(k:Int) + e := by
  let g := wordGrowthInt P (fun i => readColor s.toState (T+i))
  let d := f v
  let L := count s t
  let M := moment s f t
  let D := block s f t P
  let Q := moment s (square f) t
  let u := fun k => moment s (square f) (t+k*P)
  let A := diff u 0
  let C := diff (diff u) 0
  change ∃ a b c e : Int, ∀ k : Nat, 12*varianceNumerator s f (t+k*P) =
    d^2*g^2*(k:Int)^4 + a*(k:Int)^3 + b*(k:Int)^2 + c*(k:Int) + e
  refine ⟨4*L*d^2*g+6*C*g-12*D*d*g-6*d^2*g^2,
    12*A*g+6*L*C-12*L*d^2*g-6*C*g-12*D^2+12*D*d*g-12*M*d*g+5*d^2*g^2,
    12*A*L-6*L*C+8*L*d^2*g-24*D*M+12*M*d*g+12*Q*g,
    12*L*Q-12*M^2,fun k => ?_⟩
  have hM := moment_quadratic hd h hf ht k
  have hQ := square_moment_cubic hd h hf ht k
  have hL := count_periods hd h ht k
  change 2*(moment s f (t+k*P)-M)=2*(k:Int)*D+(k:Int)*((k:Int)-1)*(g*d) at hM
  change 6*(u k-u 0)=
    6*(k:Int)*A+3*(k:Int)*((k:Int)-1)*C+(k:Int)*((k:Int)-1)*((k:Int)-2)*(2*g*(d*d)) at hQ
  have hu0 : u 0=Q := by simp [u,Q]
  rw [hu0] at hQ
  change 6*(moment s (square f) (t+k*P)-Q)=_ at hQ
  change count s (t+k*P)=L+(k:Int)*g at hL
  have hM' : 2*moment s f (t+k*P)=2*M+2*(k:Int)*D+(k:Int)*((k:Int)-1)*g*d := by grind
  have hQ' : 6*moment s (square f) (t+k*P)=
      6*Q+6*(k:Int)*A+3*(k:Int)*((k:Int)-1)*C+2*(k:Int)*((k:Int)-1)*((k:Int)-2)*g*d^2 := by
    grind
  have uEq : 12*varianceNumerator s f (t+k*P) =
      2*count s (t+k*P)*(6*moment s (square f) (t+k*P))-
      3*(2*moment s f (t+k*P))^2 := by
    unfold varianceNumerator
    grind
  rw [uEq,hL,hM',hQ']
  exact variance_poly L g d M D Q A C k

#print axioms scaled_variance_quartic

end LangtonsAnt.BlackMoment
