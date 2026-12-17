import SnowRebatePrice
import SnowRebateBound

/-!
# Eliminate the radius without choosing the arc uniformly

The final simple arc may depend on r. First replace its observed
turn magnitude by the largest possible integer allowed by the
common square bound. Only then choose a nearest radius.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Survey
variable {V N X E D : Nat}

theorem largest (b : Nat) : ∃ x, x*x≤b ∧ ∀ y, y*y≤b → y≤x := by
  have hh : ∃ x : Nat, b<x*x := by
    refine ⟨b+1,?_⟩
    rw [Nat.succ_mul]
    omega
  obtain ⟨x,hx,hm⟩ := exists_first_nat (fun x => b<x*x) hh
  cases x with
  | zero => omega
  | succ k =>
    refine ⟨k,Nat.le_of_not_lt (hm k (by omega)),?_⟩
    intro y hy
    apply Nat.le_of_not_gt
    intro hl
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul hl hl) hy) hx

theorem nearby (x y : Nat) (a : x≤y+14) (b : y≤x+14) :
    x*x+y*y≤2*(x*y)+196 := by
  have upper (u v : Nat) (hu : u≤v) (hv : v≤u+14) :
      u*u+v*v≤2*(u*v)+196 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
    subst v
    have ht := Nat.mul_le_mul (show k≤14 by omega) (show k≤14 by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k u]
    omega
  rcases Nat.le_total x y with h|h
  · exact upper x y h b
  rw [Nat.add_comm,Nat.mul_comm x y]
  exact upper y x h a

theorem round (h : ∀ r : Nat, 4*r*E≤56*(r*r)+5*N) :
    E*E≤70*N+196 := by
  let r := (E+14)/28
  have hs := nearby (28*r) E (by unfold r;omega) (by unfold r;omega)
  rw [Nat.mul_assoc 28 r (28*r),Nat.mul_left_comm r 28 r,Nat.mul_assoc 28 r E] at hs
  have ht := h r
  rw [Nat.mul_assoc 4 r E] at ht
  omega

theorem combine (hx : X*X≤4*V+24) (he : E*E≤70*N+196)
    (hd : D≤X+E) : 2*(D*D)≤40*V+175*N+730 := by
  have ht := Fare.product (4*X) E
  rw [Nat.mul_assoc 4 X E,Nat.mul_assoc 4 X (4*X),Nat.mul_left_comm X 4 X] at ht
  have hh := Nat.mul_le_mul hd hd
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm E X] at hh
  omega

theorem separate (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := (2*(white s N:Int)-(V:Int)).natAbs
    ∃ X E : Nat, X*X≤4*V+24 ∧ E*E≤70*N+196 ∧ D≤2*R+8+X+E := by
  let V := reach s N
  let R := N-V
  let D := (2*(white s N:Int)-(V:Int)).natAbs
  obtain ⟨X,hx,hm⟩ := largest (4*V+24)
  let E := D-(2*R+8+X)
  refine ⟨X,E,hx,round ?_,by unfold E;omega⟩
  intro r
  by_cases hz : E=0
  · rw [hz,Nat.mul_zero];omega
  obtain ⟨Y,hy,ht⟩ := first_colors s N r
  have hh := hm Y hy
  change 4*r*D≤4*r*(Y+2*R+surcharge r)+5*N at ht
  have hd : D=E+(2*R+8+X) := by unfold E at *;omega
  have hu := Nat.mul_le_mul_left (4*r)
    (show Y+2*R+surcharge r≤(2*R+8+X)+14*r by unfold surcharge;omega)
  rw [Nat.mul_add (4*r) _ (14*r),Nat.mul_assoc 4 r (14*r),Nat.mul_left_comm r 14 r] at hu
  rw [hd,Nat.mul_add] at ht
  omega

theorem square (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := (2*(white s N:Int)-(V:Int)).natAbs
    let Z := D-2*R-8
    2*(Z*Z)≤40*V+175*N+730 := by
  obtain ⟨X,E,hx,he,hd⟩ := separate s N
  exact combine hx he (by omega)

#print axioms largest
#print axioms round
#print axioms separate
#print axioms square
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# Exact existence threshold down to p/q = 2/3

This includes the boundary with no strict margin in p. Only
V≤W+B is needed; unqueried initial marks need not be counted.
The explicit intercept is sufficient, not asserted optimal.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Survey
variable {p q a : Nat}

theorem active (hp : 2*(q-p)≤p) (ha : 2*(q-p)<a) :
    Fare.Active p q a (offset (q-p)) := by
  intro s N B hb
  let V := reach s N
  let R := N-V
  let u := q-p
  let D := (2*(white s N:Int)-(V:Int)).natAbs
  have hvr : V+R=N := by unfold R V;have := size s N;omega
  obtain ⟨X,hx,ht⟩ := first_colors s N (12*u)
  have hc : 3*V≤5*R+8*B+17 := by
    have := ceiling checked s N
    unfold V at *
    omega
  have hd : V≤2*B+D := by unfold D V;omega
  have he := endpoint (V:=V) (R:=R) (X:=X) (B:=B) (D:=D) u hc hx hd (by
    rw [hvr]
    exact ht)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hr := Nat.mul_le_mul_right R (show 2*u≤p from hp)
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by rw [←Nat.mul_add,hvr]
  rw [Nat.add_mul] at hq
  change q*V≤p*N+a*B+offset u
  omega

theorem active_iff (hp : 2*q≤3*p) :
    (∃ C, Fare.Active p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h.finite,?_⟩
  rintro (h|h)
  · exact ⟨0,Fare.free h⟩
  exact ⟨_,active (by omega) h⟩

theorem exists_iff (hp : 2*q≤3*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h,?_⟩
  intro h
  obtain ⟨C,hc⟩ := (active_iff hp).mpr h
  exact ⟨C,hc.finite⟩

theorem boundary_iff (u a : Nat) :
    (∃ C, Spiral.Price (2*u) (3*u) a C) ↔ u=0 ∨ 2*u<a := by
  rw [exists_iff (by omega)]
  omega

#print axioms active
#print axioms active_iff
#print axioms exists_iff
#print axioms boundary_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
