import SnowPerch

/-!
# A price wedge supported by two consecutive starts

For the ink interval from 27/11 to 5/2, the Palm predecessor
beats Palm exactly when a mark costs more than one query.
Keep the integer remainder R−1: with strict time slack it
excludes further repeat-heavy ties.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Aerie
open Survey
variable {B V R p q a u C e : Nat}

def best (p q a : Nat) := Plume.best (q-p) a+(a-p)

theorem blend (x y : Nat) (h₁ : 11*V≤27*(B+R)+61) (h₂ : 4*V≤10*B+7*R+23) :
    (22*x+4*y)*V≤(54*x+10*y)*B+(54*x+7*y)*R+(122*x+23*y) := by
  have hx := Nat.mul_le_mul_left x h₁
  have hy := Nat.mul_le_mul_left y h₂
  rw [Nat.mul_left_comm x 11 V,Nat.mul_add,Nat.mul_left_comm x 27 (B+R),
    Nat.mul_add x B R,Nat.mul_comm x 61] at hx
  rw [Nat.mul_left_comm y 4 V,Nat.mul_add,Nat.mul_add y (10*B),
    Nat.mul_left_comm y 10 B,Nat.mul_left_comm y 7 R,Nat.mul_comm y 23] at hy
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 22 x V,Nat.mul_assoc 4 y V,
    Nat.mul_assoc 54 x B,Nat.mul_assoc 10 y B,Nat.mul_assoc 54 x R,Nat.mul_assoc 7 y R]
  omega

theorem sweep (hl : 27*u≤11*a) (hh : 2*a≤5*u) (ht : 81*u+e≤2*p+31*a)
    (hr : 0<R) (h₁ : 11*V≤27*(B+R)+61) (h₂ : 4*V≤10*B+7*R+23) :
    2*(u*V)+e*(R-1)≤2*(a*B)+2*(p*R)+2*(Plume.best u a+(a-p)) := by
  let x := 5*u-2*a
  let y := 11*a-27*u
  have hm := blend x y h₁ h₂
  have hu : 22*x+4*y=2*u := by unfold x y;omega
  have ha : 54*x+10*y=2*a := by unfold x y;omega
  have hc : (54*x+7*y)+(122*x+23*y)=2*Plume.best u a+2*a := by
    unfold x y Plume.best
    omega
  have he : 54*x+7*y+e≤2*p := by unfold x y;omega
  obtain ⟨r,rfl⟩ : ∃ r, R=r+1 := ⟨R-1,by omega⟩
  have hp := Nat.mul_le_mul_right r he
  rw [Nat.add_mul (54*x+7*y) e,Nat.mul_assoc 2 p r] at hp
  rw [hu,ha,Nat.mul_assoc 2 u V,Nat.mul_assoc 2 a B,Nat.mul_succ (54*x+7*y)] at hm
  rw [Nat.add_sub_cancel,Nat.mul_succ p]
  omega

theorem repeats (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 81*(q-p)+e≤2*p+31*a)
    (f : FiniteState) (N : Nat) (hr : reach f.toState N<N) :
    2*(q*reach f.toState N)+e*(N-reach f.toState N-1)≤
      2*(p*N+a*f.black.length+best p q a) := by
  have hg := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have hs := sweep (R:=N-reach f.toState N) (B:=f.black.length) (V:=reach f.toState N)
    hl hh ht (by omega) (Perch.ends f N).1 (by omega)
  have hq := Nat.mul_le_mul_right (reach f.toState N) (show q≤p+(q-p) by omega)
  rw [Nat.add_mul] at hq
  have hn : p*N=p*reach f.toState N+p*(N-reach f.toState N) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt hr)]
  unfold best
  omega

theorem upper (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 81*(q-p)≤2*p+31*a) :
    Spiral.Price p q a (best p q a) := by
  intro f _ N
  have hs := size f.toState N
  by_cases hr : reach f.toState N<N
  · have hx := repeats (e:=0) hl hh ht f N hr
    rw [Nat.zero_mul] at hx
    omega
  have hv : reach f.toState N=N := by omega
  have hx := Perch.aligned hl hh f N
  dsimp only at hx
  rw [hv,Nat.sub_self,Nat.add_zero] at hx
  have hq := Nat.mul_le_mul_right N (show q≤p+(q-p) by omega)
  rw [Nat.add_mul] at hq
  rw [hv]
  unfold best
  omega

theorem cards (h : Spiral.Price p q a C) : 35*q≤35*p+12*a+C ∧ 35*q≤36*p+11*a+C := by
  have := Plume.palm h
  unfold Plume.best at this
  exact ⟨by omega,Perch.obstruction h⟩

theorem optimal (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 81*(q-p)≤2*p+31*a) :
    Spiral.Price p q a C ↔ best p q a≤C := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := cards h
    unfold best Plume.best
    omega
  · intro hc f hn N
    have := upper hl hh ht f hn N
    omega

#print axioms blend
#print axioms sweep
#print axioms repeats
#print axioms upper
#print axioms cards
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Aerie

/-!
# The two tests and the strict-interior equality cases
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Aerie
open Survey
variable {p q a C : Nat}

theorem cards_iff (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 81*(q-p)≤2*p+31*a) :
    Spiral.Price p q a C ↔ 35*q≤35*p+12*a+C ∧ 35*q≤36*p+11*a+C := by
  refine ⟨cards,fun h => (optimal hl hh ht).mpr ?_⟩
  unfold best Plume.best
  omega

theorem cheaper (hl : 27*(q-p)<11*a) (hh : 2*a<5*(q-p)) (ht : 81*(q-p)<2*p+31*a)
    (hp : p<a) (f : FiniteState) (N : Nat) :
    q*reach f.toState N=p*N+a*f.black.length+best p q a ↔
    f.black.length=11 ∧ N=36 ∧ reach f.toState N=35 := by
  constructor
  · intro he
    have hv := size f.toState N
    have hn : p*N=p*reach f.toState N+p*(N-reach f.toState N) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le hv]
    have hq : q*reach f.toState N=p*reach f.toState N+(q-p)*reach f.toState N := by
      rw [←Nat.add_mul,show p+(q-p)=q by omega]
    have hr : reach f.toState N<N := by
      have ha := Perch.aligned (Nat.le_of_lt hl) (Nat.le_of_lt hh) f N
      dsimp only at ha
      by_cases hx : N-reach f.toState N=0
      · rw [hx,Nat.add_zero] at ha
        rw [hx,Nat.mul_zero] at hn
        unfold best at he
        omega
      omega
    have hs := repeats (e:=1) (Nat.le_of_lt hl) (Nat.le_of_lt hh) ht f N hr
    rw [Nat.one_mul] at hs
    have hd : N-reach f.toState N=1 := by omega
    rw [hd,Nat.mul_one] at hn
    unfold best at he
    have ha := Perch.rigid hl hh f N (by rw [hd,Nat.mul_succ];omega)
    omega
  · rintro ⟨hb,rfl,hv⟩
    rw [hb,hv,Nat.mul_comm q 35,Nat.mul_comm p 36,Nat.mul_comm a 11]
    unfold best Plume.best
    omega

theorem tight_iff (hl : 27*(q-p)<11*a) (hh : 2*a<5*(q-p)) (ht : 81*(q-p)<2*p+31*a)
    (f : FiniteState) (N : Nat) :
    q*reach f.toState N=p*N+a*f.black.length+best p q a ↔
    (a≤p ∧ f.black.length=12 ∧ N=35 ∧ reach f.toState N=35) ∨
    (p≤a ∧ f.black.length=11 ∧ N=36 ∧ reach f.toState N=35) := by
  by_cases hp : a≤p
  · rw [best,Nat.sub_eq_zero_of_le hp,Nat.add_zero,Perch.tight_iff hl hh hp]
    omega
  rw [cheaper hl hh ht (by omega)]
  omega

#print axioms cards_iff
#print axioms cheaper
#print axioms tight_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Aerie
