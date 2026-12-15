import PrismWeights

/-!
# The exact mean relation under arbitrary discovery bias

Give a white discovery weight a and a black discovery weight b.
Under the induced distribution at any fixed observation count,
the weighted expected number of black discoveries equals the
weighted expected number of discoveries times b/(a+b).
Everything here is stated with cleared denominators.
-/
namespace LangtonsAnt.Pigment.Prism
set_option maxHeartbeats 0
variable {n m : Nat}

def bill (m a b r d : Nat) := bias m a b r d*(d*(a+b)+(m-r)*b)

theorem balance (t a b g : Nat) :
    t*(a+b)*(g+b)=t*a*g+t*b*(g+(a+b)) := by
  rw [Nat.mul_add _ g b,Nat.mul_add _ g (a+b),←Nat.add_assoc,
    Nat.mul_add t a b,Nat.add_mul,←Nat.mul_add t a b]
  ac_rfl

theorem bill_law (m a b : Nat) : Law m (bill m a b) := by
  intro r d h u
  unfold bill
  rw [bias_law m a b r d h u,white_term _ _ _ _ _ u,black_term,
    ←Nat.mul_add,show m-r=m-(r+1)+1 by omega,Nat.succ_mul,Nat.succ_mul]
  let g := d*(a+b)+(m-(r+1))*b
  rw [show d*(a+b)+((m-(r+1))*b+b)=g+b by unfold g;omega,
    show d*(a+b)+(a+b)+(m-(r+1))*b=g+(a+b) by unfold g;omega]
  exact balance _ _ _ _

def weighted (m a b : Nat) (f : List Bool → Nat) (xs : List Bool) :=
  atWord (bias m a b) xs * f xs

def reserve (m a b : Nat) (xs : List Bool) :=
  atWord (bias m a b) xs * ((m-span xs)*b)

theorem charged (m a b : Nat) (ls : List (List Bool)) :
    (ls.map (weighted m a b dark)).sum*(a+b)+(ls.map (reserve m a b)).sum=
      (ls.map (atWord (bill m a b))).sum := by
  induction ls with
  | nil => simp
  | cons xs ls ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [Nat.add_assoc,Nat.add_left_comm _ _ (ls.map (reserve m a b)).sum,ih]
    unfold weighted reserve atWord bill
    rw [Nat.mul_add (bias _ _ _ _ _) _ _,Nat.mul_assoc (bias _ _ _ _ _) _ _,Nat.add_assoc]

theorem queried (a b : Nat) (ls : List (List Bool)) (u : ls⊆tree m) :
    (ls.map (weighted m a b span)).sum*b+(ls.map (reserve m a b)).sum=
      (ls.map (atWord (bias m a b))).sum*(m*b) := by
  induction ls with
  | nil => simp
  | cons xs ls ih =>
    have e := (limits (u (List.mem_cons_self ..))).2
    have w := ih (fun _ h => u (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [Nat.add_assoc,Nat.add_left_comm _ _ (ls.map (reserve m a b)).sum,w,
      ←Nat.add_assoc]
    unfold weighted reserve
    rw [Nat.mul_assoc _ (span xs) b,←Nat.mul_add,←Nat.add_mul,Nat.add_sub_cancel' e]

theorem mean (n a b : Nat) :
    ((tree n).map (weighted n a b dark)).sum*(a+b)=
      ((tree n).map (weighted n a b span)).sum*b := by
  apply Nat.add_right_cancel (m:=((tree n).map (reserve n a b)).sum)
  rw [charged,queried a b _ (fun _ h => h)]
  change mass (bill n a b) n=mass (bias n a b) n*(n*b)
  rw [conserve (bill_law n a b) (Nat.le_refl _),
    conserve (bias_law n a b) (Nat.le_refl _)]
  simp [bill]

#print axioms bill_law
#print axioms mean
end LangtonsAnt.Pigment.Prism
