import BlackMoment

namespace LangtonsAnt.BlackMoment

def square (f : Point → Int) (p : Point) : Int := f p*f p

private theorem sums_add (xs : List Nat) (a b : Nat→Int) :
    (xs.map (fun i => a i+b i)).sum=(xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sums_mul (xs : List Nat) (a : Nat→Int) (c : Int) :
    (xs.map (fun i => a i*c)).sum=(xs.map a).sum*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]

private theorem expand_square (a b : Int) :
    (a+b)*(a+b)=a*a+a*(2*b)+b*b := by
  have hc : a*(2*b)=a*b+a*b := by
    rw [show 2*b=b+b by omega,Int.mul_add]
  rw [Int.add_mul,Int.mul_add,Int.mul_add,hc,Int.mul_comm b a]
  omega

theorem square_block_shift {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    block s (square f) (t+P) P = block s (square f) t P+
      block s f t P*(2*f v)+
      wordGrowthInt P (fun i => readColor s.toState (T+i))*(f v*f v) := by
  have hs (i : Nat) : impulse s (square f) (t+P+i) =
      impulse s (square f) (t+i)+impulse s f (t+i)*(2*f v)+
      turnSign (readColor s.toState (t+i))*(f v*f v) := by
    have he := (h (t+i) (by omega)).1
    change (run s.toState (t+i+P)).pos=addPoint (run s.toState (t+i)).pos v at he
    unfold impulse square
    rw [show t+P+i=t+i+P by omega,h.reads_periodic (by omega),he,hf,expand_square]
    simp only [Int.mul_add,Int.mul_assoc]
  rw [← growth_from_tail_start h ht]
  unfold block
  rw [show (List.range P).map (fun i => impulse s (square f) (t+P+i)) =
      (List.range P).map (fun i => impulse s (square f) (t+i)+impulse s f (t+i)*(2*f v)+
      turnSign (readColor s.toState (t+i))*(f v*f v))
      from List.map_congr_left (fun i _ => hs i)]
  rw [sums_add,sums_add,sums_mul,sums_mul,wordGrowthInt_eq_sum_turnSign]

theorem square_block_second_difference {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    block s (square f) (t+P+P) P + block s (square f) t P -
      2*block s (square f) (t+P) P =
      2*wordGrowthInt P (fun i => readColor s.toState (T+i))*(f v*f v) := by
  have a := square_block_shift h hf ht
  have b := square_block_shift h hf (show T≤t+P by omega)
  have c := block_shift h hf ht
  rw [growth_from_tail_start h ht] at c
  rw [c] at b
  rw [Int.add_mul] at b
  have hpoly (g d : Int) : (g*d)*(2*d)=2*g*(d*d) := by ac_rfl
  rw [hpoly] at b
  omega

/-- The exact third finite difference of the raw second moment is the
period growth times twice the square of the coordinate displacement. -/
theorem square_moment_third_difference {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s (square f) (t+P+P+P)-3*moment s (square f) (t+P+P) +
      3*moment s (square f) (t+P)-moment s (square f) t =
      2*wordGrowthInt P (fun i => readColor s.toState (T+i))*(f v*f v) := by
  have a := over_block s (square f) hd t P
  have b := over_block s (square f) hd (t+P) P
  have c := over_block s (square f) hd (t+P+P) P
  have d := square_block_second_difference h hf ht
  omega

theorem standard_square_moment {s : FiniteState} (hd : s.black.Nodup) {T : Nat} {v : Point}
    (h : StandardHighwayFrom s.toState T v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s (square f) (t+104+104+104)-3*moment s (square f) (t+104+104) +
      3*moment s (square f) (t+104)-moment s (square f) t = 24*(f v*f v) := by
  rw [square_moment_third_difference hd h.1 hf ht,
    show (fun i => readColor s.toState (T+i))=certifiedColor from
      funext (fun i => (h.2 i).trans (standardColor_eq_certifiedColor i)),
    standard_word_growthInt]
  rfl

#print axioms square_block_shift
#print axioms square_block_second_difference
#print axioms square_moment_third_difference
#print axioms standard_square_moment

def diff (u : Nat→Int) (n : Nat) : Int := u (n+1)-u n

private theorem second_arith {u : Nat→Int} {c : Int}
    (h : ∀ n, diff (diff (diff u)) n=c) (n : Nat) :
    diff (diff u) n = diff (diff u) 0+(n:Int)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h n
    change diff (diff u) (n+1)-diff (diff u) n=c at he
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem second_factor_step (n c : Int) :
    (n+1)*((n+1)-1)*c = n*(n-1)*c+2*(n*c) := by
  rw [Int.add_sub_cancel,Int.add_mul,Int.one_mul,Int.add_mul,Int.mul_sub,Int.mul_one,Int.sub_mul]
  omega

private theorem third_factor_step (n c : Int) :
    (n+1)*((n+1)-1)*((n+1)-2)*c =
      n*(n-1)*(n-2)*c+3*(n*(n-1)*c) := by
  rw [Int.add_sub_cancel,show n+1-2=n-1 by omega]
  let d := n*(n-1)*c
  have h₁ : (n+1)*n*(n-1)*c = (n+1)*d := by simp only [d,Int.mul_assoc]
  have h₂ : n*(n-1)*(n-2)*c = (n-2)*d := by dsimp [d]; ac_rfl
  rw [h₁,h₂]
  rw [Int.add_mul,Int.sub_mul,Int.one_mul]
  omega

private theorem first_quad {u : Nat→Int} {c : Int}
    (h : ∀ n, diff (diff (diff u)) n=c) (n : Nat) :
    2*diff u n=2*diff u 0+2*(n:Int)*diff (diff u) 0+(n:Int)*((n:Int)-1)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := second_arith h n
    change diff u (n+1)-diff u n = _ at he
    rw [Int.natCast_succ,second_factor_step]
    have hpoly : 2*((n:Int)+1)*diff (diff u) 0=2*(n:Int)*diff (diff u) 0+2*diff (diff u) 0 := by
      rw [Int.mul_add,Int.mul_one,Int.add_mul]
    rw [hpoly]
    omega

/-- Integer Newton expansion with no division: constant third difference
yields cubic behavior along the sampled sequence. -/
theorem cubic_expansion {u : Nat→Int} {c : Int}
    (h : ∀ n, diff (diff (diff u)) n=c) (n : Nat) :
    6*(u n-u 0) = 6*(n:Int)*diff u 0+
      3*(n:Int)*((n:Int)-1)*diff (diff u) 0+
      (n:Int)*((n:Int)-1)*((n:Int)-2)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := first_quad h n
    change 2*(u (n+1)-u n)=_ at he
    have hp₁ : 6*((n:Int)+1)*diff u 0=6*(n:Int)*diff u 0+6*diff u 0 := by
      rw [Int.mul_add,Int.mul_one,Int.add_mul]
    have hp₂ : 3*((n:Int)+1)*((n:Int)+1-1)*diff (diff u) 0 =
      3*(n:Int)*((n:Int)-1)*diff (diff u) 0+6*((n:Int)*diff (diff u) 0) := by
      have hl (x y d : Int) : 3*x*y*d=3*(x*y*d) := by simp only [Int.mul_assoc]
      rw [hl,second_factor_step,Int.mul_add,← Int.mul_assoc,← Int.mul_assoc]
      omega
    rw [Int.natCast_succ,hp₁,hp₂,third_factor_step]
    simp only [Int.mul_assoc] at he ih ⊢
    omega

theorem square_moment_cubic {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    let u := fun k => moment s (square f) (t+k*P)
    ∀ k : Nat, 6*(u k-u 0) = 6*(k:Int)*diff u 0+
      3*(k:Int)*((k:Int)-1)*diff (diff u) 0+
      (k:Int)*((k:Int)-1)*((k:Int)-2)*(2*wordGrowthInt P (fun i => readColor s.toState (T+i))*(f v*f v)) := by
  dsimp only
  apply cubic_expansion
  intro n
  have he (a : Nat) : t+(a+1)*P=t+a*P+P := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have h' := square_moment_third_difference hd h hf (t:=t+n*P) (by omega)
  dsimp only [diff]
  rw [he (n+1+1),he (n+1),he n]
  omega

#print axioms cubic_expansion
#print axioms square_moment_cubic

end LangtonsAnt.BlackMoment
