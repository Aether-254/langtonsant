import SnowLadder

/-!
# Affine charges on the restricted inverse staircase

All coefficients and intercepts are natural numbers. Only
0 ≤ R ≤ 2B is priced; there is no hypothesis on p/q.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price
open Beacon Survey

def Pays (q a p C : Nat) : Prop :=
  ∀ B R H, R≤2*B → Last B R H → q*H≤a*B+p*R+C

def Allowed (q a p : Nat) : Prop :=
  q=0 ∨ (2*q<a ∧ (8*q<a+2*p ∨ (8*q=a+2*p ∧ 4*p≤11*q)))

def cost (q : Nat) := 225*(q*q)+50*q

variable {q a p C B H R W : Nat}

theorem short (h : Pays q a p C) (hq : 0<q) : 2*q<a := by
  apply Nat.lt_of_not_ge
  intro ha
  let k := C+1
  let B := k*k
  have he : (2*k)*(2*k)≤4*B+1 := by
    rw [Nat.mul_assoc 2 k,Nat.mul_left_comm k 2 k]
    unfold B
    omega
  obtain ⟨f,hd,hb,_,_,hv,_⟩ := Spiral.exact_marks he
  obtain ⟨H,hh⟩ := exists_last B 0
  have hl : 2*B+3+2*k≤H := hh.2 _ ⟨f,hd,hb,by omega⟩
  have ht := h B 0 H (Nat.zero_le _) hh
  have hu := Nat.mul_le_mul_right B ha
  rw [Nat.mul_assoc 2 q B] at hu
  have hm := Nat.mul_le_mul_left q hl
  rw [Nat.mul_add,Nat.mul_add q,Nat.mul_left_comm q 2 B,Nat.mul_left_comm q 2 k] at hm
  have hh' := Nat.mul_le_mul_right k (show 1≤q from hq)
  rw [Nat.one_mul] at hh'
  have hk : k=C+1 := rfl
  omega

theorem long (h : Pays q a p C) : 8*q≤a+2*p := by
  apply Nat.le_of_not_gt
  intro ha
  let B := C+1
  obtain ⟨H,hh⟩ := exists_last B (2*B)
  have ht := h B (2*B) H (Nat.le_refl _) hh
  have hu := Nat.mul_le_mul_right B (show a+2*p+1≤8*q from ha)
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 2 p B,Nat.mul_assoc 8 q B] at hu
  rw [Nat.mul_left_comm p 2 B] at ht
  have hl := (baseline (Nat.le_refl _) hh).1
  have he := Nat.mul_le_mul_left q (show 8*B≤H by omega)
  rw [Nat.mul_left_comm q 8 B] at he
  have hb : B=C+1 := rfl
  omega

theorem ray (h : Pays q a p C) (he : 8*q=a+2*p) (k : Nat) :
    3*q+p+4*(p*k)≤11*(q*k)+C := by
  let B := budget k
  let R := 2*B-(1+4*k)
  have hb : budget k≤B := Nat.le_refl _
  have hr : R+1+4*k=2*B+0 := by unfold R B budget;omega
  obtain ⟨H,hh⟩ := exists_last B R
  have ht := h B R H (by omega) hh
  have hd := chart hh hb (by decide : 0≤3) hr
  have hn : H+11*k=8*B+3 := by have := (Jetty.end0 hb).1;dsimp only at hd;omega
  have h₁ := congrArg (fun x => x*B) he
  change 8*q*B=(a+2*p)*B at h₁
  rw [Nat.add_mul,Nat.mul_assoc 8 q B,Nat.mul_assoc 2 p B] at h₁
  have h₂ := congrArg (fun x => q*x) hn
  change q*(H+11*k)=q*(8*B+3) at h₂
  rw [Nat.mul_add,Nat.mul_add q (8*B),Nat.mul_left_comm q 11 k,
    Nat.mul_left_comm q 8 B,Nat.mul_comm q 3] at h₂
  have h₃ := congrArg (fun x => p*x) hr
  change p*(R+1+4*k)=p*(2*B) at h₃
  rw [Nat.mul_add,Nat.mul_succ,Nat.mul_left_comm p 4 k,
    Nat.mul_left_comm p 2 B] at h₃
  omega

theorem boundary (h : Pays q a p C) (he : 8*q=a+2*p) :
    4*p≤11*q ∧ 3*q+p≤C := by
  have hh := ray h he 0
  simp only [Nat.mul_zero] at hh
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_gt
  intro ha
  let k := C+1
  have ht := Nat.mul_le_mul_right k (show 11*q+1≤4*p from ha)
  rw [Nat.succ_mul,Nat.mul_assoc 11 q k,Nat.mul_assoc 4 p k] at ht
  have hl := ray h he k
  have hk : k=C+1 := rfl
  omega

theorem necessary (h : Pays q a p C) : Allowed q a p := by
  by_cases hq : q=0
  · exact .inl hq
  refine .inr ⟨short h (by omega),?_⟩
  rcases Nat.lt_or_eq_of_le (long h) with he|he
  · exact .inl he
  exact .inr ⟨he,(boundary h he).1⟩

#print axioms short
#print axioms long
#print axioms ray
#print axioms boundary
#print axioms necessary
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price

/-!
# Uniform sufficiency and the exact outer boundary
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price
open Beacon

variable {q a p C B H R W L : Nat}

theorem bill (hw : R+W=2*B) (ha : 2*q<a) (hb : 8*q<a+2*p) :
    q*(2*B+3*R)+B ≤ a*B+p*R := by
  have hl := Nat.mul_le_mul_right W (show 2*q+1≤a from ha)
  have hr := Nat.mul_le_mul_right R (show 8*q+1≤a+2*p from hb)
  rw [Nat.succ_mul,Nat.mul_assoc 2 q W] at hl
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 2 p R,Nat.mul_assoc 8 q R] at hr
  have hq := congrArg (fun z => q*z) hw
  have hc := congrArg (fun z => a*z) hw
  change q*(R+W)=q*(2*B) at hq
  change a*(R+W)=a*(2*B) at hc
  rw [Nat.mul_add,Nat.mul_left_comm q 2 B] at hq
  rw [Nat.mul_add,Nat.mul_left_comm a 2 B] at hc
  rw [Nat.mul_add,Nat.mul_left_comm q 2 B,Nat.mul_left_comm q 3 R]
  omega

theorem absorb (q B L : Nat) (hl : L≤30*Nat.sqrt B+50) :
    q*L≤B+cost q := by
  let x := Nat.sqrt B
  have hx : x*x≤B := Nat.sqrt_le _
  have ht := Winding.Fare.product (15*q) x
  rw [Nat.mul_assoc 15 q x,Nat.mul_assoc 15 q (15*q),
    Nat.mul_left_comm q 15 q] at ht
  have hh := Nat.mul_le_mul_left q (show L≤30*x+50 from hl)
  rw [Nat.mul_add,Nat.mul_left_comm q 30 x,Nat.mul_comm q 50] at hh
  unfold cost
  omega

theorem interior (ha : 2*q<a) (hb : 8*q<a+2*p) : Pays q a p (cost q) := by
  intro B R H hr hh
  obtain ⟨ht,_,_,hl⟩ := uniform hr hh
  have hm : scale B R≤Nat.sqrt B := Nat.min_le_right _ _
  have hu := absorb q B (gap B R H) (by omega)
  have hp := bill (W:=2*B-R) (show R+(2*B-R)=2*B by omega) ha hb
  calc
    _ = q*(2*B+3*R+gap B R H) := congrArg (fun z => q*z) ht
    _ ≤ _ := by rw [Nat.mul_add];omega

theorem transfer (hw : R+W=2*B) (he : H=2*B+3*R+L) (hb : 8*q≤a+2*p)
    (hf : q*L+p*W≤3*(q*W)+C) : q*H≤a*B+p*R+C := by
  have hl := Nat.mul_le_mul_right B hb
  rw [Nat.add_mul,Nat.mul_assoc 2 p B,Nat.mul_assoc 8 q B] at hl
  have hq := congrArg (fun z => q*z) hw
  have hp := congrArg (fun z => p*z) hw
  change q*(R+W)=q*(2*B) at hq
  change p*(R+W)=p*(2*B) at hp
  rw [Nat.mul_add,Nat.mul_left_comm q 2 B] at hq
  rw [Nat.mul_add,Nat.mul_left_comm p 2 B] at hp
  rw [he,Nat.mul_add,Nat.mul_add q (2*B),Nat.mul_left_comm q 2 B,Nat.mul_left_comm q 3 R]
  omega

theorem discount (hl : 4*L≤W+23) (hp : 4*p≤11*q) :
    q*L+p*W≤3*(q*W)+max (5*q) (3*q+p) := by
  by_cases hw : W=0
  · subst W
    have ht := Nat.mul_le_mul_left q (show L≤5 by omega)
    rw [Nat.mul_comm q 5] at ht
    simp only [Nat.mul_zero];omega
  have hh := Nat.mul_le_mul_left q hl
  rw [Nat.mul_left_comm q 4 L,Nat.mul_add,Nat.mul_comm q 23] at hh
  let k := W-1
  have hk : W=k+1 := by unfold k;omega
  have ht := Nat.mul_le_mul_right k hp
  rw [Nat.mul_assoc 4 p k,Nat.mul_assoc 11 q k] at ht
  rw [hk,Nat.mul_succ q] at hh
  rw [hk,Nat.mul_succ q,Nat.mul_succ p]
  omega

theorem outer (hb : 8*q≤a+2*p) (hp : 4*p≤11*q) :
    Pays q a p (max (5*q) (3*q+p)) := by
  intro B R H hr hh
  obtain ⟨ht,_,hl,_,_⟩ := geometry hr hh
  exact transfer (by omega : R+(2*B-R)=2*B) ht hb (discount hl hp)

theorem sufficient (h : Allowed q a p) : Pays q a p (cost q) := by
  rcases h with rfl|⟨ha,hb|⟨he,hp⟩⟩
  · intro B R H _ _;simp
  · exact interior ha hb
  intro B R H hr hh
  have := outer (Nat.le_of_eq he) hp B R H hr hh
  unfold cost
  omega

theorem criterion (q a p : Nat) : (∃ C : Nat, Pays q a p C) ↔ Allowed q a p :=
  ⟨fun ⟨_,h⟩ => necessary h,fun h => ⟨_,sufficient h⟩⟩

theorem sharp (he : 8*q=a+2*p) (hl : 2*q≤p) (hp : 4*p≤11*q) :
    Pays q a p C ↔ 3*q+p≤C := by
  refine ⟨fun h => (boundary h he).2,?_⟩
  intro hc B R H hr hh
  have := outer (Nat.le_of_eq he) hp B R H hr hh
  omega

#print axioms bill
#print axioms absorb
#print axioms interior
#print axioms transfer
#print axioms discount
#print axioms outer
#print axioms sufficient
#print axioms criterion
#print axioms sharp
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price
