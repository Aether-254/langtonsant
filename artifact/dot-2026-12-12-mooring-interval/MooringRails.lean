import MooringShare

/-!
# The two oriented lower bounds on cut allocation

A larger per-cut discount on the first side gives one
lower bound on the credits that side must receive. Taking
the largest of these finitely many bounds is exact.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {r l f c u e : Nat}

theorem Line.slope (h : Line b d) (g : Line u d) : b=u := by
  cases h <;> cases g <;> rfl

def over (g : Nat → Nat → Nat) :=
  max (g 1 0) (max (g 2 1) (max (g 3 3) (max (g 4 6)
    (max (g 5 12) (max (g 7 28) (g 11 80))))))

theorem over_iff {g : Nat → Nat → Nat} :
    over g≤n ↔ ∀ b d, Line b d → g b d≤n := by
  simp only [over,Nat.max_le]
  constructor
  · intro h b d y
    cases y <;> simp_all
  intro q
  exact ⟨q _ _ .one,q _ _ .two,q _ _ .three,q _ _ .four,
    q _ _ .five,q _ _ .seven,q _ _ .eleven⟩

def claim (r l f c b d u e : Nat) :=
  if e<d then (b*r+u*l-(f+e*(c+2))-1)/(d-e) else 0

def demand (r l f c : Nat) :=
  over fun b d => over fun u e => claim r l f c b d u e

theorem charge_balance (h : i+j=c) (p : e≤d) :
    d*(i+1)+e*(j+1)=(d-e)*(i+1)+e*(c+2) := by
  have k := congrArg (fun z => z*(i+1)) (Nat.sub_add_cancel p)
  change (d-e+e)*(i+1)=d*(i+1) at k
  rw [Nat.add_mul] at k
  rw [show c+2=i+1+(j+1) by omega, Nat.mul_add e (i+1) (j+1)]
  omega

theorem claim_iff (h : i+j=c) (p : e<d) :
    claim r l f c b d u e ≤ i ↔ b*r+u*l ≤ f+d*(i+1)+e*(j+1) := by
  rw [claim,ite_eq_left p,←floor_cut _ (show 0<d-e by omega)]
  have q := charge_balance h (Nat.le_of_lt p)
  omega

theorem demand_iff (h : i+j=c) :
    demand r l f c≤i ↔
      ∀ b d u e, Line b d → Line u e → e<d →
        b*r+u*l ≤ f+d*(i+1)+e*(j+1) := by
  rw [demand,over_iff]
  constructor
  · intro a b d u e v w p
    exact (claim_iff h p).mp (over_iff.mp (a b d v) u e w)
  intro q b d v
  apply over_iff.mpr
  intro u e w
  by_cases p : e<d
  · exact (claim_iff h p).mpr (q b d u e v w p)
  rw [claim,ite_eq_right p]
  exact Nat.zero_le _

#print axioms Line.slope
#print axioms over_iff
#print axioms charge_balance
#print axioms claim_iff
#print axioms demand_iff
end LangtonsAnt.Foreland.Mooring
