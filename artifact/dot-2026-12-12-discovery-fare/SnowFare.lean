import SnowErased
import SnowSpiral

/-!
# Absorbing repeats without a strict time margin

V is the number of distinct queries, W the number of distinct
initially white queries, R=N−V. The budget B need only satisfy
V≤W+B, so the argument also applies directly to active ink.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey

variable {B V R X q p a C : Nat}

theorem square (hs : (V-2*B-5*R)*(V-2*B-5*R)≤4*V+24)
    (hc : 3*V≤5*R+8*B+17) :
    let Z := V-2*B-5*R
    (Z+1)*(Z+1)≤12*B+59 := by
  let Z := V-2*B-5*R
  change (Z+1)*(Z+1)≤12*B+59
  change Z*Z≤4*V+24 at hs
  by_cases hh : Z=0
  · rw [hh];omega
  have ht : V=2*B+5*R+Z := by unfold Z at *;omega
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

theorem active (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    let Z := V-2*B-5*R
    (Z+1)*(Z+1)≤12*B+59 := by
  have hc := ceiling checked s N
  have h : reach s N-2*B-5*(N-reach s N)≤
      (2*(white s N:Int)-(reach s N:Int)).natAbs-5*(N-reach s N) := by omega
  exact square (Nat.le_trans (Nat.mul_le_mul h h) (Erased.first_colors s N)) (by omega)

theorem product (x y : Nat) : 2*(x*y)≤x*x+y*y := by
  have ge (u v : Nat) (h : u≤v) : 2*(u*v)≤u*u+v*v := by
    have ht := Nat.mul_le_mul_left (v-u) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm v u] at ht
    have := Nat.mul_le_mul_left u h
    have := Nat.mul_le_mul_right v h
    omega
  rcases Nat.le_total x y with h|h
  · exact ge x y h
  · rw [Nat.mul_comm x y,Nat.add_comm];exact ge y x h

theorem absorb (u : Nat) (h : (X+1)*(X+1)≤12*B+59) :
    u*X+u≤B+3*(u*u)+4 := by
  have ht := product (6*u) (X+1)
  rw [Nat.mul_assoc 6 u (X+1),Nat.mul_succ u X,
    Nat.mul_assoc 6 u (6*u),Nat.mul_left_comm u 6 u] at ht
  omega

def offset (u : Nat) := 3*(u*u)+4-u

/-- The exact time boundary: there is no spare coefficient of R. -/
theorem endpoint (u : Nat) (h : (V-2*B-5*R+1)*(V-2*B-5*R+1)≤12*B+59) :
    u*V≤5*u*R+(2*u+1)*B+offset u := by
  have ha := absorb (X:=V-2*B-5*R) u h
  have hh := Nat.mul_le_mul_left u (show V≤2*B+5*R+(V-2*B-5*R) by omega)
  rw [Nat.mul_add,Nat.mul_add u (2*B),Nat.mul_left_comm u 2 B,
    Nat.mul_left_comm u 5 R] at hh
  rw [Nat.succ_mul (2*u) B,Nat.mul_assoc 5 u R,Nat.mul_assoc 2 u B]
  unfold offset
  omega

/-- The price at any larger time coefficient, with the same intercept. -/
theorem upper (hp : 5*(q-p)≤p) (ha : 2*(q-p)<a)
    (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    q*reach s N≤p*N+a*B+offset (q-p) := by
  let V := reach s N
  let R := N-V
  let u := q-p
  have he : u*V≤5*u*R+(2*u+1)*B+offset u :=
    endpoint (V:=V) (R:=R) (B:=B) u (active s N B hb)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hr := Nat.mul_le_mul_right R (show 5*u≤p from hp)
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R V;have := size s N;omega]
  rw [Nat.add_mul] at hq
  change q*V≤p*N+a*B+offset u
  omega

#print axioms square
#print axioms active
#print axioms absorb
#print axioms endpoint
#print axioms upper
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare

/-!
# Exact threshold for an affine discovery law at and above 5/6

Necessity requires only the separate all-fresh spiral families.
Sufficiency here includes arbitrary revisits and, with the active
bill, arbitrary underlying boards. No optimal intercept is claimed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey

def Active (p q a C : Nat) := ∀ s : State, ∀ N B, reach s N≤white s N+B →
    q*reach s N≤p*N+a*B+C

variable {p q a C : Nat}

theorem Active.finite (h : Active p q a C) : Spiral.Price p q a C := by
  intro f _ N
  exact h f.toState N f.black.length
    (charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N)

theorem free (hq : q≤p) : Active p q a 0 := by
  intro s N _ _
  have := Nat.mul_le_mul hq (size s N)
  omega

theorem zero (p a : Nat) : Active p 0 a 0 := free (Nat.zero_le _)

theorem exact_boundary {u a : Nat} (ha : 2*u<a) :
    Active (5*u) (6*u) a (offset u) := by
  intro s N B hb
  have hh := upper (p:=5*u) (q:=6*u) (a:=a) (by omega) (by omega) s N B hb
  rwa [show 6*u-5*u=u by omega] at hh

theorem necessary (h : Spiral.Price p q a C) : q≤p ∨ 2*(q-p)<a := by
  by_cases hp : q≤p
  · exact .inl hp
  have := Spiral.strict h (by omega)
  omega

theorem enough (hp : 5*q≤6*p) (ha : q≤p ∨ 2*(q-p)<a) :
    ∃ C, Active p q a C := by
  rcases ha with h|h
  · exact ⟨0,free h⟩
  exact ⟨_,upper (by omega) h⟩

theorem exists_iff (hp : 5*q≤6*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => necessary h,?_⟩
  intro h
  obtain ⟨C,hc⟩ := enough hp h
  exact ⟨C,hc.finite⟩

theorem active_iff (hp : 5*q≤6*p) :
    (∃ C, Active p q a C) ↔ q≤p ∨ 2*(q-p)<a :=
  ⟨fun ⟨_,h⟩ => necessary h.finite,enough hp⟩

theorem boundary_iff (u a : Nat) :
    (∃ C, Spiral.Price (5*u) (6*u) a C) ↔ u=0 ∨ 2*u<a := by
  rw [exists_iff (by omega)]
  omega

#print axioms Active.finite
#print axioms free
#print axioms zero
#print axioms exact_boundary
#print axioms necessary
#print axioms exists_iff
#print axioms active_iff
#print axioms boundary_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
