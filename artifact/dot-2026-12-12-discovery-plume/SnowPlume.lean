import SnowFourFifths
import SnowPalm
import SnowClear

/-!
# An interval with a twelve-mark optimum

Use the two endpoint rates (27,11) and (5,2), respectively
charging 40 and 5 per repeat. The same twelve-mark experiment
is tight at both endpoints, so integer interpolation is exact.
No fresh enumeration is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Plume
open Survey
variable {B V R p q a C u x y : Nat}

theorem turned (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    8*reach s N≤18*B+36*(N-reach s N)+101 := by
  obtain ⟨c,m,hs,hp,hg⟩ := (Erased.clean s).quarter_abs N
  rw [Erased.repeat_count,Thirteen.exact_gain] at hg
  unfold Stream.gain at hg
  have hm := Erased.sublength hs hp
  have ht := Compass.unsigned c hs 2
  rw [Compass.rate] at ht
  have := size s N
  omega

theorem fresh (f : FiniteState) {N : Nat} (hv : reach f.toState N=N) :
    11*N≤27*f.black.length+61 := by
  have hg := Square.marks f hv
  by_cases hb : f.black.length≤12
  · omega
  by_cases hn : N≤35
  · omega
  have hs := Glaze.Clear.above35 hv (by omega)
  have hc := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have hh := (Compass.finite_linear f hv).2
  unfold Compass.excess at hh
  omega

theorem repeated (hr : 1≤R) (hc : 4*V≤10*B+7*R+23)
    (ht : 8*V≤18*B+36*R+101) :
    11*V≤27*B+40*R+61 ∧ 2*V≤5*B+5*R+10 := by
  have hh : 44*V≤108*B+99*R+308 := by omega
  by_cases he : R=1 <;> omega

theorem ends (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    let B := f.black.length
    let R := N-V
    11*V≤27*B+40*R+61 ∧ 2*V≤5*B+5*R+10 := by
  dsimp only
  by_cases hv : reach f.toState N=N
  · have := fresh f hv
    have := Square.marks f hv
    omega
  have hb := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have ht := turned f.toState N f.black.length hb
  have hc := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have := size f.toState N
  exact repeated (by omega) (by omega) ht

/-- The adjacent endpoint slopes have determinant one. -/
theorem blend (x y : Nat) (h₁ : 11*V≤27*B+40*R+61) (h₂ : 2*V≤5*B+5*R+10) :
    (11*x+2*y)*V≤(27*x+5*y)*B+(40*x+5*y)*R+(61*x+10*y) := by
  have hx := Nat.mul_le_mul_left x h₁
  have hy := Nat.mul_le_mul_left y h₂
  rw [Nat.mul_left_comm x 11 V,Nat.mul_add,Nat.mul_add x (27*B),
    Nat.mul_left_comm x 27 B,Nat.mul_left_comm x 40 R,Nat.mul_comm x 61] at hx
  rw [Nat.mul_left_comm y 2 V,Nat.mul_add,Nat.mul_add y (5*B),
    Nat.mul_left_comm y 5 B,Nat.mul_left_comm y 5 R,Nat.mul_comm y 10] at hy
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 11 x V,Nat.mul_assoc 2 y V,
    Nat.mul_assoc 27 x B,Nat.mul_assoc 5 y B,Nat.mul_assoc 40 x R,Nat.mul_assoc 5 y R]
  omega

def best (u a : Nat) := 35*u-12*a

theorem price (hl : 27*u≤11*a) (hh : 2*a≤5*u) (ht : 65*u≤p+25*a)
    (h₁ : 11*V≤27*B+40*R+61) (h₂ : 2*V≤5*B+5*R+10) :
    u*V≤a*B+p*R+best u a := by
  let x := 5*u-2*a
  let y := 11*a-27*u
  have hm := blend x y h₁ h₂
  have hu : 11*x+2*y=u := by unfold x y;omega
  have ha : 27*x+5*y=a := by unfold x y;omega
  have hc : 61*x+10*y=best u a := by unfold x y best;omega
  have hp := Nat.mul_le_mul_right R (show 40*x+5*y≤p by unfold x y;omega)
  rw [hu,ha,hc] at hm
  omega

theorem upper (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 65*(q-p)≤p+25*a) :
    Spiral.Price p q a (best (q-p) a) := by
  intro f _ N
  have hs := size f.toState N
  have he := price hl hh ht (ends f N).1 (ends f N).2
  have hq := Nat.mul_le_mul_right (reach f.toState N) (show q≤p+(q-p) by omega)
  rw [Nat.add_mul] at hq
  have hn : p*N=p*reach f.toState N+p*(N-reach f.toState N) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le hs]
  omega

theorem palm (h : Spiral.Price p q a C) : best (q-p) a≤C := by
  obtain ⟨hd,hb,hv⟩ := Helix.palm_checked
  have hp := h _ hd 35
  rw [hv,hb,Nat.mul_comm q 35,Nat.mul_comm p 35,Nat.mul_comm a 12] at hp
  unfold best
  omega

theorem optimal (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (ht : 65*(q-p)≤p+25*a) :
    Spiral.Price p q a C ↔ best (q-p) a≤C := by
  refine ⟨palm,?_⟩
  intro hc f hn N
  have := upper hl hh ht f hn N
  omega

#print axioms turned
#print axioms fresh
#print axioms repeated
#print axioms ends
#print axioms blend
#print axioms price
#print axioms upper
#print axioms palm
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Plume

/-!
# Rigidity of the optimum inside the interval

Decrease p by one to force zero repeats. Then perturb the ink
price in both directions at elevenfold scale. This pins the
mark count, not the shape of a realizing board.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Plume
open Survey
variable {B V R p q a u : Nat}

theorem exposed (hl : 27*u<11*a) (hh : 2*a<5*u) (ht : 65*u<p+25*a)
    (h₁ : 11*V≤27*B+40*R+61) (h₂ : 2*V≤5*B+5*R+10)
    (he : u*V=a*B+p*R+best u a) :
    R=0 ∧ B=12 ∧ V=35 := by
  have hp := price (p:=p-1) (Nat.le_of_lt hl) (Nat.le_of_lt hh) (by omega) h₁ h₂
  have hr : R=0 := by
    rw [Nat.sub_mul,Nat.one_mul] at hp
    have hpr := Nat.mul_le_mul_right R (show 1≤p by omega)
    rw [Nat.one_mul] at hpr
    omega
  subst R
  have hd := price (R:=0) (V:=V) (B:=B) (p:=65*(11*u)) (u:=11*u) (a:=11*a-1)
    (by omega) (by omega) (by omega) h₁ h₂
  have hi := price (R:=0) (V:=V) (B:=B) (p:=65*(11*u)) (u:=11*u) (a:=11*a+1)
    (by omega) (by omega) (by omega) h₁ h₂
  rw [Nat.mul_assoc 11 u V,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc 11 a B,Nat.mul_zero] at hd
  rw [Nat.mul_assoc 11 u V,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 11 a B,Nat.mul_zero] at hi
  rw [Nat.mul_zero] at he
  have hB := Nat.mul_le_mul_right B (show 1≤11*a by omega)
  rw [Nat.one_mul,Nat.mul_assoc 11 a B] at hB
  unfold best at he hd hi
  have hb : B=12 := by omega
  refine ⟨rfl,hb,Nat.eq_of_mul_eq_mul_left (by omega : 0<u) ?_⟩
  rw [hb,Nat.mul_comm a 12] at he
  rw [Nat.mul_comm u 35]
  omega

theorem tight_iff (hl : 27*(q-p)<11*a) (hh : 2*a<5*(q-p)) (ht : 65*(q-p)<p+25*a)
    (f : FiniteState) (N : Nat) :
    q*reach f.toState N=p*N+a*f.black.length+best (q-p) a ↔
    f.black.length=12 ∧ N=35 ∧ reach f.toState N=35 := by
  constructor
  · intro he
    let V := reach f.toState N
    have hs : V≤N := size f.toState N
    have hn : p*N=p*V+p*(N-V) := by rw [←Nat.mul_add,Nat.add_sub_of_le hs]
    have hq : q*V=p*V+(q-p)*V := by
      rw [←Nat.add_mul,show p+(q-p)=q by omega]
    change q*V=_ at he
    rw [hn,hq] at he
    unfold V at he
    obtain ⟨hr,hb,hv⟩ := exposed hl hh ht (ends f N).1 (ends f N).2 (by omega)
    exact ⟨hb,by unfold V at hs;omega,hv⟩
  · rintro ⟨hb,rfl,hv⟩
    rw [hb,hv,Nat.mul_comm q 35,Nat.mul_comm p 35,Nat.mul_comm a 12]
    unfold best
    omega

#print axioms exposed
#print axioms tight_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Plume
