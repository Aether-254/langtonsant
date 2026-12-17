import SnowSounding
import SnowBeacon

/-!
# The inverse staircase in the dense range

For a fixed initial mark count B and repeat budget R ≤ 2B put
W = 2B−R. The endpoint H has gap L = H−2B−3R ≥ 2. Its upper
bounds come from the experiment at H, while the two independent
lower bounds use the optimum at H+1. That experiment must
contain a repeat, *even when the allowed R is zero*.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder
open Beacon Surf Survey

def gap (B R H : Nat) := H-(2*B+3*R)

def scale (B R : Nat) := min ((2*B-R+7)/4) (Nat.sqrt B)

variable {B R H W L : Nat}

theorem baseline (hr : R≤2*B) (hh : Last B R H) :
    2*B+3*R+2≤H ∧ 4*H≤11*R+10*B+23 := by
  let n := 2*B+3*R+2
  obtain ⟨f,hd,hb,hv⟩ := Harbor.lower B n (by unfold n;omega)
  have hl : Fits B R n := by
    unfold Harbor.base at hv
    unfold n at hv ⊢
    exact ⟨f,hd,hb,by omega⟩
  have := hh.1.bound
  unfold Beacon.upper at this
  exact ⟨hh.2 _ hl,by omega⟩

theorem geometry (hr : R≤2*B) (hh : Last B R H) :
    let L := gap B R H
    let W := 2*B-R
    H=2*B+3*R+L ∧ 2≤L ∧ 4*L≤W+23 ∧
      2*((L-8)*(L-8))≤1720*B+1805 ∧
      (L-3*R-2)*(L-3*R-2)≤8*B+20*R+28 := by
  have hb := baseline hr hh
  obtain ⟨_,hv,_⟩ := hh.plateau
  have he : excess H B (H-R)=gap B R H := by unfold gap excess;omega
  have hi := hv.upper
  dsimp only at hi
  rw [he] at hi
  obtain ⟨f,_,hf,ht⟩ := hv.1
  have hs := Winding.Erased.finite f H
  dsimp only at hs
  have ht' : H-reach f.toState H=R := by omega
  have hg : reach f.toState H-2*f.black.length-5*R-2=gap B R H-3*R-2 := by
    unfold gap;omega
  rw [ht',hg,hf] at hs
  dsimp only
  have hh' : H=2*B+3*R+gap B R H := by unfold gap;omega
  omega

theorem sources (hr : R≤2*B) (hh : Last B R H) :
    let L := gap B R H
    let W := 2*B-R
    12*W≤3*(L*L)+24*L+64 ∧
    (W+7≤4*L ∨ 8*B≤5*(L*L)+37) := by
  obtain ⟨ht,hl,_,_,_⟩ := geometry hr hh
  let L := gap B R H
  change 2≤L at hl
  change H=2*B+3*R+L at ht
  change 12*(2*B-R)≤3*(L*L)+24*L+64 ∧
    (2*B-R+7≤4*L ∨ 8*B≤5*(L*L)+37)
  by_cases hi : H+1≤8*B
  · have hv := hh.plateau.2.2
    have hx := Sounding.inverse (by omega) hi (by omega) hv
    have hy := Breakwater.east hv
    let S := excess (H+1) B (H-R)
    have he : L=S+2 := by unfold S excess;omega
    have hs : L*L=S*S+4*S+4 := by
      rw [he,Nat.add_mul,Nat.mul_add S,Nat.mul_add 2,Nat.mul_comm S 2]
      omega
    dsimp only at hx hy
    unfold S at hs he
    omega
  omega

theorem lower (hr : R≤2*B) (hh : Last B R H) :
    let L := gap B R H
    let W := 2*B-R
    4*W≤(L+5)*(L+5) ∧ scale B R≤L+1 := by
  obtain ⟨ht,hs⟩ := sources hr hh
  have hl := (geometry hr hh).2.1
  let L := gap B R H
  change 2≤L at hl
  change 4*(2*B-R)≤(L+5)*(L+5) ∧ scale B R≤L+1
  refine ⟨?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_add L,Nat.mul_add 5,Nat.mul_comm L 5]
    unfold L;omega
  unfold scale
  rcases hs with he|he
  · unfold L;omega
  by_cases hx : Nat.sqrt B≤L+1
  · omega
  have hm := Nat.mul_le_mul (show L+2≤Nat.sqrt B by omega)
    (show L+2≤Nat.sqrt B by omega)
  rw [Nat.add_mul,Nat.mul_add L,Nat.mul_add 2,Nat.mul_comm L 2] at hm
  have := Nat.sqrt_le B
  unfold L at hm
  omega

#print axioms baseline
#print axioms geometry
#print axioms sources
#print axioms lower
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder

/-!
# Uniform estimates and the near-all-fresh regime

The second estimate retains the leading coefficient of the
all-fresh winding inequality whenever the repeat budget is
small compared with the square root of B.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder
open Beacon

variable {B H R L r : Nat}

theorem bridge (h : 2*((L-8)*(L-8))≤1720*B+1805) :
    L≤30*Nat.sqrt B+50 := by
  have hr := Nat.lt_succ_sqrt B
  rw [Nat.succ_mul,Nat.mul_succ] at hr
  apply Nat.le_of_not_gt
  intro he
  have hx : 30*Nat.sqrt B+43≤L-8 := by omega
  have hm := Nat.mul_le_mul hx hx
  rw [Breakwater.binomial] at hm
  omega

theorem uniform (hr : R≤2*B) (hh : Last B R H) :
    let L := gap B R H
    let P := scale B R
    H=2*B+3*R+L ∧ 2≤L ∧ P≤L+1 ∧ L≤30*P+50 := by
  obtain ⟨he,hl,hw,hu,_⟩ := geometry hr hh
  refine ⟨he,hl,(lower hr hh).2,?_⟩
  have := bridge hu
  dsimp only [scale]
  omega

theorem leading_lower (hr : R≤2*B) (hl : 4*(2*B-R)≤(L+5)*(L+5)) :
    Nat.sqrt (8*B)≤L+R+5 := by
  let x := L+5
  have hh : 8*B≤(x+R)*(x+R) := by
    have ht := Nat.mul_le_mul_right R (show 5≤x by unfold x;omega)
    rw [Nat.add_mul,Nat.mul_add x,Nat.mul_add R,Nat.mul_comm R x]
    change 4*(2*B-R)≤x*x at hl
    omega
  apply Nat.le_of_not_gt
  intro he
  have hg : x+R+1≤Nat.sqrt (8*B) := by unfold x;omega
  have ht := Nat.mul_le_mul hg hg
  rw [Nat.succ_mul,Nat.mul_succ] at ht
  have := Nat.sqrt_le (8*B)
  omega

theorem leading_upper (hu : (L-3*R-2)*(L-3*R-2)≤8*B+20*R+28) :
    L≤Nat.sqrt (8*B)+6*R+8 := by
  let x := Nat.sqrt (8*B)
  have hh : 8*B<(x+1)*(x+1) := Nat.lt_succ_sqrt _
  rw [Nat.succ_mul x (x+1),Nat.mul_succ x x] at hh
  apply Nat.le_of_not_gt
  intro he
  have hl : x+(3*R+6)≤L-3*R-2 := by unfold x;omega
  have hm := Nat.mul_le_mul hl hl
  rw [Nat.add_mul x,Nat.mul_add x,Nat.mul_add (3*R+6),
    Nat.mul_comm (3*R+6) x,Breakwater.binomial,Nat.mul_add x,Nat.mul_comm x 6] at hm
  omega

theorem leading (hr : R≤2*B) (hh : Last B R H) :
    2*B+2*R+Nat.sqrt (8*B)≤H+5 ∧ H≤2*B+9*R+Nat.sqrt (8*B)+8 := by
  obtain ⟨he,_,_,_,hu⟩ := geometry hr hh
  have := leading_upper hu
  have := leading_lower hr (lower hr hh).1
  omega

theorem exists_bounds (B R : Nat) (hr : R≤2*B) :
    ∃ H L, Last B R H ∧ H=2*B+3*R+L ∧
      2≤L ∧ scale B R≤L+1 ∧ L≤30*scale B R+50 ∧
      2*B+2*R+Nat.sqrt (8*B)≤H+5 ∧ H≤2*B+9*R+Nat.sqrt (8*B)+8 := by
  obtain ⟨H,hh⟩ := exists_last B R
  obtain ⟨he,hl,ht,hu⟩ := uniform hr hh
  exact ⟨H,_,hh,he,hl,ht,hu,leading hr hh⟩

#print axioms bridge
#print axioms uniform
#print axioms leading_lower
#print axioms leading_upper
#print axioms leading
#print axioms exists_bounds
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder
