import SnowCompassFinal
import SnowFringeTariff
import Init.Data.Nat.Sqrt.Lemmas

/-!
# A two-query approximation for every initial ink count

The closed-form lower limit is a fully used witness. The upper
bound allows arbitrary unqueried initial sites. Both limits are
for exact distinct support size and do not impose a box radius.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Near
open Spiral.Twin Survey

def Feasible (B N : Nat) :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState N=N

def floor (B : Nat) := 2*B+1+Nat.sqrt (8*B+4)

theorem witness (B : Nat) : Witness B (floor B) := by
  unfold floor
  rw [Nat.add_assoc]
  apply Fringe.quadratic
  have := Nat.sqrt_le (8*B+4)
  rw [Nat.add_comm 1,Nat.mul_succ,Nat.succ_mul]
  omega

theorem attained (B : Nat) : Feasible B (floor B) := by
  obtain ⟨f,hf,hb,_,_,hv,_⟩ := witness B
  exact ⟨f,hf,hb,hv⟩

variable {B D N m : Nat}

/-- The linear test handles the small excesses left over by rounding
the square. No enumeration of words or of black configurations. -/
theorem shortfall (hs : (D-2)*(D-2)≤8*B+28) (hc : 3*D≤2*B+17)
    (hl : 4*D≤2*B+27) (ht : 8*D≤2*B+83) :
    (D-3)*(D-3)≤8*B+4 := by
  let x := D-3
  change x*x≤8*B+4
  by_cases hx : x≤2
  · have := Nat.mul_le_mul hx hx;omega
  have hd : D=x+3 := by unfold x;omega
  by_cases hg : 12≤x
  · rw [show D-2=x+1 by omega,Nat.mul_succ,Nat.succ_mul] at hs
    omega
  by_cases he : x=3 ∨ x=4 ∨ x=5 ∨ x=11
  · rcases he with he|he|he|he <;> rw [he] <;> omega
  have hp := Nat.mul_le_mul_left (x-6) (show x≤10 by omega)
  rw [Nat.sub_mul x 6 x,Nat.sub_mul x 6 10] at hp
  have := Nat.mul_le_mul_right x (show 6≤x by omega)
  omega

theorem cap (h : Feasible B N) : N≤floor B+2 := by
  obtain ⟨f,_,rfl,hv⟩ := h
  let x := Compass.excess f N-3
  obtain ⟨h₁,h₂⟩ := Compass.finite_linear f hv
  have hc : 3*Compass.excess f N≤2*f.black.length+17 := by
    have := ceiling checked f.toState N
    have := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
    unfold Compass.excess
    omega
  have hs : x*x≤8*f.black.length+4 :=
    shortfall (Compass.finite_square f hv) hc h₁ h₂
  by_cases he : x≤Nat.sqrt (8*f.black.length+4)
  · unfold floor
    unfold x Compass.excess at he
    omega
  have hi : (Nat.sqrt (8*f.black.length+4)).succ≤x := by omega
  have := Nat.mul_le_mul hi hi
  have := Nat.lt_succ_sqrt (8*f.black.length+4)
  omega

theorem shorter (h : Feasible B N) (hm : m≤N) : Feasible B m := by
  obtain ⟨f,hf,hb,hv⟩ := h
  have hg := (Survey.gap f.toState m (N-m)).2
  rw [Nat.add_sub_of_le hm] at hg
  have := size f.toState m
  exact ⟨f,hf,hb,by omega⟩

private theorem bounded (B L : Nat) (hz : Feasible B 0) :
    ∃ t, t≤L ∧ Feasible B t ∧ ∀ n, n≤L → Feasible B n → n≤t := by
  induction L with
  | zero => exact ⟨0,Nat.le_refl _,hz,fun n hn _ => hn⟩
  | succ L ih =>
    by_cases he : Feasible B (L+1)
    · exact ⟨L+1,Nat.le_refl _,he,fun n hn _ => hn⟩
    obtain ⟨t,ht,hf,hm⟩ := ih
    refine ⟨t,by omega,hf,?_⟩
    intro n hn h
    by_cases hs : n=L+1
    · rw [hs] at h;contradiction
    exact hm n (by omega) h

theorem within_two (B : Nat) : ∃ j, j≤2 ∧ ∀ n, Feasible B n ↔ n≤floor B+j := by
  obtain ⟨t,ht,hf,hm⟩ := bounded B (floor B+2) (shorter (attained B) (Nat.zero_le _))
  have hg := hm _ (by omega : floor B≤floor B+2) (attained B)
  refine ⟨t-floor B,by omega,?_⟩
  intro n
  rw [Nat.add_sub_of_le hg]
  exact ⟨fun h => hm n (cap h) h,fun h => shorter hf h⟩

#print axioms witness
#print axioms shortfall
#print axioms cap
#print axioms within_two
end LangtonsAnt.Oblique.Clock.Snow.Winding.Near

/-!
# Leading coefficients of squared all-fresh excess

The B-version has a strict threshold, while the N-version attains
its endpoint. Each obstructing experiment has its own finite seed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Near
open Survey Spiral.Twin

def delta (s : State) (N : Nat) := (2*(white s N:Int)-(N:Int)).natAbs

def OnTime (q a C : Nat) :=
  ∀ s : State, ∀ N, reach s N=N → q*(delta s N*delta s N)≤a*N+C

def OnInk (q a C : Nat) :=
  ∀ f : FiniteState, f.black.Nodup → ∀ N, reach f.toState N=N →
    q*(Compass.excess f N*Compass.excess f N)≤a*f.black.length+C

variable {q a C : Nat}

private theorem am (x y : Nat) : 2*(x*y)≤x*x+y*y := by
  have ge (u v : Nat) (h : u≤v) : 2*(u*v)≤u*u+v*v := by
    have ht := Nat.mul_le_mul_left (v-u) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm v u] at ht
    have := Nat.mul_le_mul_left u h
    have := Nat.mul_le_mul_right v h
    omega
  rcases Nat.le_total x y with h|h
  · exact ge x y h
  · rw [Nat.mul_comm x y,Nat.add_comm];exact ge y x h

theorem ink_upper (ha : 8*q<a) : OnInk q a (32*(q*q)+32*q+3) := by
  intro f _ N hv
  let B := f.black.length
  let D := Compass.excess f N
  have h : D*D≤8*B+4*D+24 := Compass.finite f hv
  have ht := am (16*q+2) D
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add (16*q),Nat.mul_assoc 16 q D,
    Nat.mul_assoc 16 q (16*q),Nat.mul_left_comm q 16] at ht
  have hg := Nat.mul_le_mul_left q h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 8 B,Nat.mul_left_comm q 4 D] at hg
  have hh := Nat.mul_le_mul_right B (show 8*q+1≤a by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hh
  change q*(D*D)≤a*B+_
  omega

theorem time_upper (ha : 4*q≤a) : OnTime q a (24*q) := by
  intro s N hv
  let D := delta s N
  have h : D*D≤4*N+24 := Compass.colors hv
  have hg := Nat.mul_le_mul_left q h
  rw [Nat.mul_add,Nat.mul_left_comm q 4 N,←Nat.mul_assoc 4 q N,Nat.mul_comm q 24] at hg
  have hh := Nat.mul_le_mul_right N ha
  change q*(D*D)≤a*N+24*q
  omega

theorem family (j : Nat) :
    let B := 2*(j*(j+1))
    let D := 4*j+3
    let N := 2*B+D
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState N=N ∧
      delta f.toState N=D ∧ Compass.excess f N=D ∧ D*D=8*B+2*D+3 ∧ D*D+2*D=4*N+3 := by
  obtain ⟨f,hf,hb,_,_,hv,hw⟩ := Fringe.sample j
  have := Fringe.vertex j
  refine ⟨f,hf,hb,hv,?_,?_,this,?_⟩
  · unfold delta;omega
  · unfold Compass.excess;omega
  · omega

theorem ink_lower (h : OnInk q a C) (hq : 0<q) : 8*q<a := by
  apply Nat.lt_of_not_ge
  intro ha
  let j := C+1
  let B := 2*(j*(j+1))
  let D := 4*j+3
  obtain ⟨f,hf,hb,hv,_,hd,he,_⟩ := family j
  have hh := h f hf _ hv
  rw [hb,hd,he] at hh
  change q*(8*B+2*D+3)≤a*B+C at hh
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 8 B,Nat.mul_left_comm q 2 D] at hh
  have hc := Nat.mul_le_mul_right B ha
  rw [Nat.mul_assoc 8 q B] at hc
  have ht := Nat.mul_le_mul_right D hq
  rw [Nat.one_mul] at ht
  have : C<D := by unfold D j;omega
  omega

theorem time_lower (h : OnTime q a C) : 4*q≤a := by
  apply Nat.le_of_not_gt
  intro ha
  let j := 8*q+C+1
  let B := 2*(j*(j+1))
  let D := 4*j+3
  let N := 2*B+D
  obtain ⟨f,_,_,hv,hd,_,_,he⟩ := family j
  have hh := h f.toState _ hv
  change q*(delta f.toState N*delta f.toState N)≤a*N+C at hh
  rw [hd] at hh
  change q*(D*D)≤a*N+C at hh
  have ht := congrArg (fun x => q*x) he
  change q*(D*D+2*D)=q*(4*N+3) at ht
  rw [Nat.mul_add,Nat.mul_add q (4*N),Nat.mul_left_comm q 2 D,Nat.mul_left_comm q 4 N] at ht
  have hc := Nat.mul_le_mul_right N (show a+1≤4*q by omega)
  rw [Nat.succ_mul,Nat.mul_assoc 4 q N] at hc
  have hd' : q*D=4*(q*j)+3*q := by
    unfold D
    rw [Nat.mul_add,Nat.mul_left_comm q 4,Nat.mul_comm q 3]
  have hj : 8*(q*j)≤j*j := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold j;omega)
  have hm : N=4*(j*j)+4*j+D := by
    unfold N B
    rw [Nat.mul_succ]
    omega
  have : C<j := by unfold j;omega
  omega

theorem time_iff : (∃ C, OnTime q a C) ↔ 4*q≤a :=
  ⟨fun ⟨_,h⟩ => time_lower h,fun h => ⟨_,time_upper h⟩⟩

theorem ink_iff : (∃ C, OnInk q a C) ↔ q=0 ∨ 8*q<a := by
  constructor
  · rintro ⟨C,h⟩
    by_cases hq : q=0
    · exact .inl hq
    exact .inr (ink_lower h (by omega))
  · rintro (rfl|h)
    · exact ⟨0,fun _ _ _ _ => by simp⟩
    · exact ⟨_,ink_upper h⟩

#print axioms family
#print axioms ink_upper
#print axioms ink_lower
#print axioms time_upper
#print axioms time_lower
#print axioms time_iff
#print axioms ink_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Near

/-!
# The strict slope threshold for all-fresh windows

Only experiments with V=N are charged here. The endpoint
2(q−p)=a is impossible even for such windows. Any positive
slack admits a finite intercept; no optimal intercept is claimed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding
open Spiral.Twin Survey

def SimplePrice (p q a C : Nat) :=
  ∀ f : FiniteState, f.black.Nodup → ∀ N, reach f.toState N=N →
    q*N≤p*N+a*f.black.length+C

variable {p q a C : Nat}

theorem lower (h : SimplePrice p q a C) : Fringe.Test p q a C := by
  intro B D hd
  obtain ⟨f,hf,hb,_,_,hv,_⟩ := Fringe.quadratic hd
  have := h f hf _ hv
  rwa [hb] at this

theorem upper (ha : 2*(q-p)<a) :
    let R := 2*(q-p)+1
    SimplePrice p q a (2*(R*R)) := by
  dsimp only
  let u := q-p
  let R := 2*u+1
  intro f _ N hv
  have hg := finite_linear f hv R
  have hc := Nat.mul_le_mul_right f.black.length (show R≤a by unfold R u;omega)
  have hq := Nat.mul_le_mul_right N (show q≤p+u by unfold u;omega)
  rw [Nat.add_mul] at hq
  have ht : R*N=2*(u*N)+N := by unfold R;rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [ht,Nat.mul_assoc 2 R] at hg
  change q*N≤p*N+a*f.black.length+2*(R*R)
  omega

theorem iff_slope : (∃ C, SimplePrice p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  constructor
  · rintro ⟨C,h⟩
    by_cases hp : q≤p
    · exact .inl hp
    exact .inr (Fringe.strict_test (lower h) (by omega))
  · rintro (hp|ha)
    · refine ⟨0,?_⟩
      intro f _ N _
      have := Nat.mul_le_mul_right N hp
      omega
    · exact ⟨_,upper ha⟩

#print axioms lower
#print axioms upper
#print axioms iff_slope
end LangtonsAnt.Oblique.Clock.Snow.Winding
