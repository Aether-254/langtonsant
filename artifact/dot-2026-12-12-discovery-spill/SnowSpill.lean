import SnowShoreCompare

/-!
# The exact contact beyond the restricted repeat range

In the unrestricted part R>2B, the even rail hits the reserve
bound exactly at R=2B+1. At repeat prices 5q ≤ 2p, moving
farther out cannot improve the score. The gap splits into
a slope penalty and the shortfall from the reserve bound.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Spill
open Beacon Survey

variable {B R H q a p C : Nat}

theorem reserve (hh : Last B R H) : 2*H≤5*R+6*B+11 := by
  obtain ⟨f,hd,hb,hv⟩ := hh.1
  have he := (hh.forced f hd hb hv).1
  have ht := Hail.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) H
  omega

theorem edge (B : Nat) : Last B (2*B+1) (8*B+8) := by
  obtain ⟨hd,hb,_,hv,_⟩ := Rail.even B
  have hf : Fits B (2*B+1) (8*B+8) := ⟨Rail.evenLine B,hd,hb,by omega⟩
  obtain ⟨H,hh⟩ := exists_last B (2*B+1)
  have := hh.2 _ hf
  have := reserve hh
  rw [←show H=8*B+8 by omega]
  exact hh

theorem gap (hp : 5*q≤2*p) (hr : 2*B<R) (hh : Last B R H) :
    2*(q*H+p*(2*B+1)) + (2*p-5*q)*(R-(2*B+1)) +
      q*(5*R+6*B+11-2*H) = 2*(q*(8*B+8)+p*R) := by
  let k := R-(2*B+1)
  let e := 5*R+6*B+11-2*H
  have ht := reserve hh
  have h₁ : 2*H+e=16*B+16+5*k := by unfold k e;omega
  have h₂ := congrArg (fun z => q*z) h₁
  change q*(2*H+e)=q*(16*B+16+5*k) at h₂
  rw [Nat.mul_add q (2*H),Nat.mul_left_comm q 2 H,
      Nat.mul_add q (16*B+16),Nat.mul_add q (16*B),
      Nat.mul_left_comm q 16 B,Nat.mul_comm q 16,Nat.mul_left_comm q 5 k] at h₂
  have h₃ := congrArg (fun z => z*k) (Nat.sub_add_cancel hp)
  change (2*p-5*q+5*q)*k=2*p*k at h₃
  rw [Nat.add_mul,Nat.mul_assoc 5 q k,Nat.mul_assoc 2 p k] at h₃
  have h₄ := congrArg (fun z => p*z) (show 2*B+1+k=R by unfold k;omega)
  change p*(2*B+1+k)=p*R at h₄
  rw [Nat.mul_add p (2*B+1)] at h₄
  change 2*(q*H+p*(2*B+1))+(2*p-5*q)*k+q*e=2*(q*(8*B+8)+p*R)
  rw [Nat.mul_add q (8*B),Nat.mul_left_comm q 8 B,Nat.mul_comm q 8]
  omega

theorem dominates (hp : 5*q≤2*p) (hr : 2*B<R) (hh : Last B R H) :
    q*H+p*(2*B+1)≤q*(8*B+8)+p*R := by
  have := gap hp hr hh
  omega

theorem ties (hp : 5*q≤2*p) (hr : 2*B<R) (hh : Last B R H) :
    q*H+p*(2*B+1)=q*(8*B+8)+p*R ↔
      (5*q=2*p ∨ R=2*B+1) ∧ (q=0 ∨ 2*H=5*R+6*B+11) := by
  have he := gap hp hr hh
  have ht := reserve hh
  have h₁ : (2*p-5*q)*(R-(2*B+1))=0 ↔ 5*q=2*p ∨ R=2*B+1 := by
    rw [Nat.mul_eq_zero]
    omega
  have h₂ : q*(5*R+6*B+11-2*H)=0 ↔ q=0 ∨ 2*H=5*R+6*B+11 := by
    rw [Nat.mul_eq_zero]
    omega
  rw [←h₁,←h₂]
  omega

#print axioms reserve
#print axioms edge
#print axioms gap
#print axioms dominates
#print axioms ties
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Spill

/-!
# The unrestricted price needs just one extra contact

No division by q or p is used. In particular the comparison
at zero coefficients has the same statement. The necessary
long-slope inequality comes from the restricted price alone.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Spill
open Beacon Shore Winding

def Outside (q a p C : Nat) : Prop :=
  ∀ B R H, 2*B<R → Last B R H → q*H≤a*B+p*R+C

variable {B R H q a p C D : Nat}

theorem outside_iff (hp : 5*q≤2*p) :
    Outside q a p C ↔ 8*q≤a+2*p ∧ 8*q≤p+C := by
  constructor
  · intro h
    have hc := h 0 1 8 (by omega) Shore.blank
    refine ⟨?_,by omega⟩
    apply Nat.le_of_not_gt
    intro he
    let B := p+C+1
    have hb := h B (2*B+1) (8*B+8) (by omega) (edge B)
    rw [Nat.mul_add q,Nat.mul_succ p,Nat.mul_left_comm q 8 B,Nat.mul_comm q 8,
        Nat.mul_left_comm p 2 B] at hb
    have ht := Nat.mul_le_mul_right B (show a+2*p+1≤8*q from he)
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 2 p B,Nat.mul_assoc 8 q B] at ht
    have : B=p+C+1 := rfl
    omega
  rintro ⟨ha,hc⟩ B R H hr hh
  have hl := dominates hp hr hh
  rw [Nat.mul_succ p,Nat.mul_add q,Nat.mul_left_comm q 8 B,Nat.mul_comm q 8,
      Nat.mul_left_comm p 2 B] at hl
  have hu := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul,Nat.mul_assoc 2 p B,Nat.mul_assoc 8 q B] at hu
  omega

theorem one_contact (hp : 5*q≤2*p) :
    Whole q a p C ↔ Pays q a p C ∧ 8*q≤p+C := by
  constructor
  · intro h
    have := h 0 1 8 Shore.blank
    exact ⟨fun B R H _ => h B R H,by omega⟩
  rintro ⟨h,hc⟩ B R H hh
  rcases Nat.lt_or_ge (2*B) R with hr|hr
  · exact (outside_iff hp).mpr ⟨Price.long h,hc⟩ B R H hr hh
  exact h B R H hr hh

theorem no_extra (hp : 4*q≤p) :
    Whole q a p C ↔ Pays q a p C := by
  rw [one_contact (by omega : 5*q≤2*p)]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have := h 0 0 4 (by omega) Pylon.zero
  omega

theorem zero (a p C : Nat) : Whole 0 a p C ∧ Pays 0 a p C := by
  have hh : Whole 0 a p C := by intro B R H _;simp
  exact ⟨hh,(no_extra (by omega : 4*0≤p)).mp hh⟩

theorem intercept (hp : 5*q≤2*p) (hd : ∀ C, Pays q a p C ↔ D≤C) :
    Whole q a p C ↔ max D (8*q-p)≤C := by
  rw [one_contact hp,hd]
  omega

theorem least (hp : 5*q≤2*p) (hd : ∀ C, Pays q a p C ↔ D≤C) :
    Skyline.least (p-q) p a=some (max D (8*q-p)) := by
  apply (Shore.optimal hp).mpr
  exact ⟨(intercept hp hd).mpr (Nat.le_refl _),fun _ => (intercept hp hd).mp⟩

#print axioms outside_iff
#print axioms one_contact
#print axioms no_extra
#print axioms zero
#print axioms intercept
#print axioms least
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Spill
