import ShapeTube

/-!
# Recovering the normal from a translating tail

The scale-free condition is W ≤ H·min(a,b); the right side can be
used as the actual width by monotonicity. An opposite-sign translation
v determines an intrinsic positive normal (|v.y|,|v.x|), with no gcd
normalization and no need to bound a search over supplied normals.
-/

namespace LangtonsAnt.Oblique.Test

variable {a b H u w : Nat} {s : State} {v : Point}

def width (H a b : Nat) := H * stepSize a b

theorem tangent_ratio (hz : linear a b v = 0) : a * v.1.natAbs = b * v.2.natAbs := by
  change (a:Int)*v.1+(b:Int)*v.2=0 at hz
  have he := congrArg Int.natAbs (Int.neg_eq_of_add_eq_zero hz)
  simpa only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using he

theorem mul_min (m x y : Nat) : m * min x y = min (m*x) (m*y) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.mul_le_mul_left _ h)]
  · rw [Nat.min_eq_right h,Nat.min_eq_right (Nat.mul_le_mul_left _ h)]

theorem width_scale (he : a*u=b*w) (H : Nat) : b*width H w u = u*width H a b := by
  unfold width stepSize
  rw [Nat.mul_left_comm b H, Nat.mul_left_comm u H, mul_min b w u, mul_min u a b, ← he, Nat.mul_comm a u,
    Nat.mul_comm b u]

theorem normal_scale (he : a*u=b*w) (z : Point) :
    b * (linear w u z).natAbs = u * (linear a b z).natAbs := by
  have hx : (a:Int)*u = (b:Int)*w := by
    simpa only [Int.ofNat_eq_natCast,Int.natCast_mul] using congrArg Int.ofNat he
  have hh : (b:Int)*linear w u z = (u:Int)*linear a b z := by
    simp only [linear,Int.mul_add,← Int.mul_assoc]
    rw [← hx,Int.mul_comm (a:Int) (u:Int),Int.mul_comm (b:Int) (u:Int)]
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hh

theorem intrinsic_fit (h : Fits (tube a b (width H a b)) s) (hb : 0 < b)
    (he : a*u=b*w) : Fits (tube w u (width H w u)) s := by
  intro i j
  have hz : (linear a b (delta s i j)).natAbs ≤ width H a b := of_decide_eq_true (h i j)
  apply decide_eq_true
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [normal_scale he, width_scale he]
  exact Nat.mul_le_mul_left _ hz

def Slanted (H : Nat) (s : State) :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a ≠ b ∧ Fits (tube a b (width H a b)) s

def tilted (v : Point) :=
  (0 < v.1.natAbs ∧ 0 < v.2.natAbs ∧ v.2.natAbs ≠ v.1.natAbs)

def intrinsic (H : Nat) (v : Point) :=
  tube v.2.natAbs v.1.natAbs (width H v.2.natAbs v.1.natAbs)

theorem Slanted.pump (h : Slanted H s) (hf : FiniteSupport s.board) :
    ∃ t P : Nat, ∃ v : Point, 0 < P ∧ P ≤ periodCap 0 H ∧ HighwayFrom s t P v ∧
      tilted v ∧ Fits (intrinsic H v) s ∧ (intrinsic H v).allowed v = true := by
  obtain ⟨a,b,ha,hb,hne,hs⟩ := h
  obtain ⟨B,ht⟩ := fits_tube.mp hs
  have hk := scale_positive ha hb
  have hc : Cone s 0 H := by
    have he := ht.cone hk (r := 0) (by rw [Nat.mul_one]; exact Nat.min_le_left _ _)
      (Nat.min_le_right _ _)
    rw [width,Nat.mul_div_cancel _ hk,run_zero] at he
    exact he
  obtain ⟨t,P,m,n,hp,ho,hd,hbnd,hh,_⟩ := hc.effective hf
  have he : a*m.natAbs = b*n.natAbs := tangent_ratio (ht.tangent hh)
  have hm : 0 < m.natAbs := by unfold Opposite at ho; omega
  have hn : 0 < n.natAbs := by unfold Opposite at ho; omega
  have hx : n.natAbs ≠ m.natAbs := by
    intro hx
    rw [hx] at he
    exact hne (Nat.mul_right_cancel hm he)
  refine ⟨t,P,(m,n),hp,Nat.le_trans hbnd (Nat.mul_le_mul_right _ hd),hh,
    ⟨hm,hn,hx⟩,intrinsic_fit hs hb he,decide_eq_true ho.normal⟩

end LangtonsAnt.Oblique.Test
