import PrismMean

/-!
# Squared discovery-color fluctuations

An integer centered score is d(a+b)-rb. Its weighted second
moment is ab times the weighted mean of r, not ab times n.
-/
namespace LangtonsAnt.Pigment.Prism
set_option maxHeartbeats 1000000

def square (a b r d : Nat) :=
  (((d:Int)*((a:Int)+b) - (r:Int)*b)^2).natAbs

theorem center (a b r d : Nat) :
    (a+b)*(square a b r d+b*a)=a*square a b (r+1) d+b*square a b (r+1) (d+1) := by
  apply Int.ofNat_inj.mp
  simp only [square,Int.natCast_mul,Int.natCast_add,Int.natCast_one,
    Int.natAbs_of_nonneg (Int.sq_nonneg _)]
  grind

def hedge (m a b r d : Nat) :=
  bias m a b r d * (square a b r d+(m-r)*b*a)

theorem hedge_law (m a b : Nat) : Law m (hedge m a b) := by
  intro r d h u
  unfold hedge
  rw [bias_law m a b r d h u,white_term _ _ _ _ _ u,black_term,
    ←Nat.mul_add,show m-r=m-(r+1)+1 by omega,Nat.succ_mul,Nat.add_mul]
  have e := center a b r d
  grind

def squareAt (a b : Nat) (xs : List Bool) := square a b (span xs) (dark xs)

theorem balanced (m a b : Nat) (ls : List (List Bool)) :
    (ls.map (weighted m a b (squareAt a b))).sum+(ls.map (reserve m a b)).sum*a=
      (ls.map (atWord (hedge m a b))).sum := by
  induction ls with
  | nil => simp
  | cons xs ls ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [Nat.add_assoc,Nat.add_left_comm _ _ ((ls.map (reserve m a b)).sum*a),ih]
    unfold weighted reserve atWord hedge squareAt
    rw [Nat.mul_add (bias _ _ _ _ _) _ _,Nat.mul_assoc (bias _ _ _ _ _) _ _,Nat.add_assoc]

theorem fluctuation (n a b : Nat) :
    ((tree n).map (weighted n a b (squareAt a b))).sum=
      ((tree n).map (weighted n a b span)).sum*b*a := by
  apply Nat.add_right_cancel (m:=((tree n).map (reserve n a b)).sum*a)
  rw [balanced,←Nat.add_mul,queried a b _ (fun _ h => h)]
  change mass (hedge n a b) n=mass (bias n a b) n*(n*b)*a
  rw [conserve (hedge_law n a b) (Nat.le_refl _),conserve (bias_law n a b) (Nat.le_refl _)]
  simp [hedge,square,Nat.mul_assoc]

#print axioms center
#print axioms hedge_law
#print axioms fluctuation
end LangtonsAnt.Pigment.Prism
