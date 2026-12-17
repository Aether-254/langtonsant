import SnowFare

/-!
# Conditional arithmetic at time price p=2u

Read D as the absolute imbalance of first visits, R as the count
of repeat times, and V as the count of distinct queried sites.
The premises are numerical inequalities only. No geometric
hypothesis is asserted by this module.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
variable {V R B X D : Nat}

def offset (u : Nat) := 204*(u*u)+8*u+5

theorem endpoint (u : Nat)
    (hc : 3*V≤5*R+8*B+17)
    (hx : X*X≤4*V+24) (hd : V≤2*B+D)
    (hr : 4*(12*u)*D≤4*(12*u)*(X+2*R+(14*(12*u)+8))+5*(V+R)) :
    u*V≤2*u*R+(2*u+1)*B+offset u := by
  rw [Nat.succ_mul (2*u) B,Nat.mul_assoc 2 u B,Nat.mul_assoc 2 u R]
  by_cases hh : V≤2*B+2*R
  · have hv := Nat.mul_le_mul_left u hh
    rw [Nat.mul_add,Nat.mul_left_comm u 2 B,Nat.mul_left_comm u 2 R] at hv
    omega
  have hn : V+R≤8*B+43 := by omega
  have hm : V≤6*B+29 := by omega
  have ht := Fare.product (72*u) X
  rw [Nat.mul_assoc 72 u X,Nat.mul_assoc 72 u (72*u),Nat.mul_left_comm u 72 u] at ht
  have hv := Nat.mul_le_mul_left u hd
  rw [Nat.mul_add,Nat.mul_left_comm u 2 B] at hv
  rw [←Nat.mul_assoc 4 12 u,←Nat.mul_assoc 14 12 u] at hr
  change 48*u*D≤48*u*(X+2*R+(168*u+8))+5*(V+R) at hr
  rw [Nat.mul_assoc 48 u D,Nat.mul_assoc 48 u _,Nat.mul_add u (X+2*R),
    Nat.mul_add u X (2*R),Nat.mul_add u (168*u),Nat.mul_left_comm u 2 R,
    Nat.mul_left_comm u 168 u,Nat.mul_comm u 8] at hr
  unfold offset
  omega

#print axioms endpoint
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
