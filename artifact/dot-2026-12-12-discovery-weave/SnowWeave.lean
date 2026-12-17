import SnowRebateFinal
import SnowRatchet
import SnowFareActive

/-!
# Interpolating the rail and the geometric endpoint

Write u=max(q−p,0). For 7u≤4p≤8u let x=2u−p and d=4p−7u.
Then u=4x+d and p=7x+2d. Add x copies of the rail bound and
one geometric law with excess d, which uses a single extra unit
of ink price. Above this interval x vanishes and d=u.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Weave
open Survey
variable {p q a B u : Nat}

def cost (p u : Nat) := 23*(2*u-p) + Rebate.offset (u-4*(2*u-p))

theorem blend (x d : Nat) (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    (4*x+d)*V ≤ (7*x+2*d)*R+(10*x+(2*d+1))*B+(23*x+Rebate.offset d) := by
  let V := reach s N
  let R := N-V
  have hvr : V+R=N := by unfold R V;have := size s N;omega
  have ht : 4*V≤7*R+10*B+23 := by
    have := Glaze.bound s N
    unfold V at *
    omega
  have hw := Nat.mul_le_mul_left x ht
  rw [Nat.mul_left_comm x 4 V,Nat.mul_add,Nat.mul_add x (7*R),Nat.mul_left_comm x 7 R,
    Nat.mul_left_comm x 10 B,Nat.mul_comm x 23] at hw
  have hr := Rebate.active (q:=3*d) (p:=2*d) (a:=2*d+1) (by omega) (by omega) s N B hb
  change 3*d*V≤2*d*N+(2*d+1)*B+Rebate.offset (3*d-2*d) at hr
  have he : d*N=d*V+d*R := by rw [←Nat.mul_add,hvr]
  rw [show 3*d-2*d=d by omega,Nat.mul_assoc 3 d V,Nat.mul_assoc 2 d N] at hr
  change (4*x+d)*V ≤ (7*x+2*d)*R+(10*x+(2*d+1))*B+(23*x+Rebate.offset d)
  rw [Nat.add_mul,Nat.add_mul (7*x),Nat.add_mul (10*x),Nat.mul_assoc 4 x V,
    Nat.mul_assoc 7 x R,Nat.mul_assoc 2 d R,Nat.mul_assoc 10 x B]
  omega

theorem rate (hp : 7*u≤4*p) (ht : 6*u<2*p+a) (hs : 2*u<a)
    (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    u*reach s N≤p*(N-reach s N)+a*B+cost p u := by
  let x := 2*u-p
  let d := u-4*x
  have hh := blend x d s N B hb
  dsimp only at hh
  have hv : 4*x+d=u := by unfold d x;omega
  have hr : 7*x+2*d≤p := by unfold d x;omega
  have hi : 10*x+(2*d+1)≤a := by unfold d x;omega
  rw [hv] at hh
  have := Nat.mul_le_mul_right (N-reach s N) hr
  have := Nat.mul_le_mul_right B hi
  change u*reach s N≤p*(N-reach s N)+a*B+(23*x+Rebate.offset d)
  omega

theorem upper (hp : 7*q≤11*p) (hq : p<q) (ht : 6*q<8*p+a) (hs : 2*(q-p)<a) :
    Fare.Active p q a (cost p (q-p)) := by
  intro s N B hb
  have hh := rate (p:=p) (u:=q-p) (a:=a) (by omega) (by omega) hs s N B hb
  have hv : p*N=p*reach s N+p*(N-reach s N) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (size s N)]
  have he : q*reach s N=p*reach s N+(q-p)*reach s N := by
    rw [←Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hq)]
  omega

#print axioms blend
#print axioms rate
#print axioms upper
end LangtonsAnt.Oblique.Clock.Snow.Winding.Weave

/-!
# Complete existence diagram for 3q≤5p

At exactly 7q=11p the train inequality is weak. Above it the
ratcheted rail and the all-fresh spiral impose separate strict
conditions. The intercept need not be the same as for a train.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Weave
variable {p q a : Nat}

def Admits (p q a : Nat) : Prop :=
  q≤p ∨ (11*p≤7*q ∧ 6*q≤8*p+a) ∨ (7*q<11*p ∧ 6*q<8*p+a ∧ 2*(q-p)<a)

instance (p q a : Nat) : Decidable (Admits p q a) := by
  unfold Admits;infer_instance

theorem low (hp : 3*q≤5*p) (hl : 11*p≤7*q) :
    (∃ C, Spiral.Price p q a C) ↔ 6*q≤8*p+a := by
  refine ⟨fun ⟨_,h⟩ => (Glaze.force h).1,?_⟩
  intro hm
  exact ⟨10*q,(Glaze.affine hp hl a (10*q)).mpr (by omega)⟩

theorem high (hh : 7*q<11*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ (6*q<8*p+a ∧ 2*(q-p)<a) := by
  constructor
  · rintro ⟨C,h⟩
    rcases Fare.necessary h with hq|hs
    · exact .inl hq
    exact .inr ⟨Ratchet.costs_more hh h,hs⟩
  rintro (hq|⟨ht,hs⟩)
  · exact ⟨0,(Fare.free hq).finite⟩
  by_cases hq : q≤p
  · exact ⟨0,(Fare.free hq).finite⟩
  exact ⟨_,(upper (Nat.le_of_lt hh) (by omega) ht hs).finite⟩

theorem exists_iff (hp : 3*q≤5*p) :
    (∃ C, Spiral.Price p q a C) ↔ Admits p q a := by
  unfold Admits
  rcases (show 11*p≤7*q ∨ 7*q<11*p by omega) with hl|hh
  · rw [low hp hl];omega
  rw [high hh];omega

theorem active_iff (hp : 3*q≤5*p) :
    (∃ C, Fare.Active p q a C) ↔ Admits p q a := by
  exact (exists_congr (fun _ => Fare.identical.symm)).trans (exists_iff hp)

theorem boundary (k a : Nat) :
    (∃ C, Spiral.Price (7*k) (11*k) a C) ↔ 10*k≤a := by
  rw [low (by omega) (by omega)]
  omega

theorem middle (hp : 7*q<11*p) (ht : 3*p≤2*q) :
    (∃ C, Spiral.Price p q a C) ↔ 6*q<8*p+a := by
  rw [high hp]
  omega

theorem decision (hp : 3*q≤5*p) :
    decide (Admits p q a)=true ↔ ∃ C, Spiral.Price p q a C := by
  rw [decide_eq_true_eq,exists_iff hp]

#print axioms low
#print axioms high
#print axioms exists_iff
#print axioms active_iff
#print axioms boundary
#print axioms middle
#print axioms decision
end LangtonsAnt.Oblique.Clock.Snow.Winding.Weave
