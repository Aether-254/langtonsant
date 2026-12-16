import SnowFourFifths

/-!
# Size bounds on every violation, down to the time slope 4/5

Write u=q−p. At a≥2u+1, the doubled law with ink coefficient
4u+1 leaves a spare mark. The strict violation needs at least
4R+2B+1 different queries, reducing the admissible number of
repeats even at p=4u. This argument requires no finite support.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Telescope
open Survey
variable {p q a B C N : Nat} {s : State}

theorem over (hp : 4*q≤5*p) (hq : p<q) (ha : 2*(q-p)<a)
    (hb : reach s N≤white s N+B)
    (h : p*N+a*B+C<q*reach s N) :
    B+2*(C+1)≤Quarter.offset (2*(q-p)) ∧
    4*(N-reach s N)+2*B<reach s N ∧
    7*(N-reach s N)≤2*B+14 ∧ 21*N≤72*B+231 := by
  let V := reach s N
  let R := N-V
  let u := q-p
  have hv : V≤N := size s N
  change p*N+a*B+C<q*V at h
  change V≤white s N+B at hb
  have hc : 3*V≤5*R+8*B+17 := by
    have hh := ceiling checked s N
    change 8*white s N≤5*N+17 at hh
    unfold R
    omega
  have hy := Quarter.upper (q:=2*q) (p:=2*p) (a:=4*u+1)
    (by omega) (by unfold u;omega) s N B hb
  change 2*q*V≤2*p*N+(4*u+1)*B+Quarter.offset (2*q-2*p) at hy
  rw [show 2*q-2*p=2*u by unfold u;omega,Nat.mul_assoc 2 q V,Nat.mul_assoc 2 p N] at hy
  have hi := Nat.mul_le_mul_right B (show 4*u+1+1≤2*a by unfold u;omega)
  rw [Nat.add_mul (4*u+1) 1 B,Nat.one_mul,Nat.mul_assoc 2 a B] at hi
  have hx : B+2*(C+1)≤Quarter.offset (2*u) := by omega
  have hr := Nat.mul_le_mul_right R (show 4*u≤p by unfold u;omega)
  rw [Nat.mul_assoc 4 u R] at hr
  have ha' := Nat.mul_le_mul_right B (show 2*u≤a by unfold u;omega)
  rw [Nat.mul_assoc 2 u B] at ha'
  have he : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R;omega]
  have he' : q*V=p*V+u*V := by
    rw [←Nat.add_mul,show p+u=q by unfold u;omega]
  have ht : 4*R+2*B<V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    rw [Nat.mul_add,Nat.mul_left_comm u 4 R,Nat.mul_left_comm u 2 B]
    omega
  have hg : 7*R≤2*B+14 := by omega
  have hn : 21*N≤72*B+231 := by unfold R at hg hc;omega
  exact ⟨hx,ht,hg,hn⟩

#print axioms over
end LangtonsAnt.Oblique.Clock.Snow.Winding.Telescope
