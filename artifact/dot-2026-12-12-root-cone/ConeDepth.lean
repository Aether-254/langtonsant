import ConeCurrent

/-!
# Straight and transverse propagation

A transverse turn doubles the contribution of the next port. Straight
propagation has coefficient one, which lets us charge the bounding rays
linearly and use an exponential only for the strictly interior sites.
-/

namespace LangtonsAnt.RangePower.Root.Cone
open Patch (Guard Rim)
noncomputable section

def cap (K h : Nat) := (2*K+1)*2^h

def reach (A : List Point) (q : Point) := q∈A ∨ Rim A q

variable {A : List Point} {p q : Point} {s : State} {n K h d : Nat}

theorem reach_push (h : p ∈ A) (a : Bool) : reach A (push a p) := by
  by_cases hm : push a p ∈ A
  · exact Or.inl hm
  · exact Or.inr ⟨hm,p,h,adjacent _ _⟩

theorem cap_le (K h : Nat) : 2*K+1 ≤ cap K h :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem cap_double (K h : Nat) : cap K (h+1) = cap K h * 2 := by
  simp [cap,Nat.pow_succ,Nat.mul_assoc]

theorem cone_bound (g : Guard s n A K) (hr : Ready s n p) (hp : reach A p)
    (hc : count A (closed p) ≤ h) (a : Bool) :
    arm s n a p + K + 1 ≤ cap K h := by
  induction h using Nat.strongRecOn generalizing p a with
  | ind h ih =>
    rcases hp with hp | hp
    · have hf := single a hp
      have hu := single (!a) hp
      have hx := hr.cross a
      have hb : cap K h = cap K (h-1)*2 := by
        conv => lhs;rw [show h=h-1+1 by omega,cap_double]
      have hy := cap_le K (h-1)
      by_cases hh : push a p ∈ A
      · by_cases ht : push (!a) p ∈ A
        · have hv := double a hp ht
          have hw := double (!a) hp (by simpa only [Bool.not_not] using hh)
          have hm := ih (h-2) (by omega) (hr.advance a) (Or.inl hh) (by omega) a
          have hk := ih (h-2) (by omega) (hr.advance (!a)) (Or.inl ht) (by omega) (!a)
          have hd : cap K h = cap K (h-2)*2*2 := by
            conv => lhs;rw [show h=h-2+1+1 by omega,cap_double,cap_double]
          omega
        · have hm := ih (h-1) (by omega) (hr.advance a) (Or.inl hh) (by omega) a
          have hk := Nat.le_trans (arm_le s n _ (!a)) (g _ ⟨ht,p,hp,adjacent _ _⟩)
          omega
      · have hk := ih (h-1) (by omega) (hr.advance (!a)) (reach_push hp _) (by omega) (!a)
        have hm := Nat.le_trans (arm_le s n _ a) (g _ ⟨hh,p,hp,adjacent _ _⟩)
        omega
    · have hv := Nat.le_trans (arm_le s n p a) (g _ hp)
      have hb := cap_le K h
      omega

theorem ray_bound (g : Guard s n A K) (hr : Ready s n p) (hp : reach A p)
    (a : Bool) (hc : count A (ray a p) ≤ h)
    (hd : count A (closed (push (!a) p)) ≤ d) :
    arm s n a p + h*(2*K+1) ≤ K + 2*(h*cap K d) := by
  induction h generalizing p with
  | zero =>
    have he : Rim A p := by
      rcases hp with hp | hp
      · have := along a hp
        omega
      · exact hp
    simpa using Nat.le_trans (arm_le s n p a) (g _ he)
  | succ h ih =>
    rcases hp with hp | hp
    · have hf := along a hp
      have hv := ih (hr.advance a) (reach_push hp _) (by omega)
        (Nat.le_trans (inward _ _ _) hd)
      have hw := cone_bound g (hr.advance (!a)) (reach_push hp _) hd (!a)
      have hx := hr.cross a
      rw [Nat.succ_mul h,Nat.succ_mul h]
      omega
    · have hv := Nat.le_trans (arm_le s n p a) (g _ hp)
      have hb := Nat.mul_le_mul_left (h+1) (cap_le K d)
      omega

theorem quadrant (g : Guard s n A K) (hp : p ∈ A)
    (hd : count A (strict p) ≤ d) :
    visits s n p + 2*(rays A p*(2*K+1)) ≤ 4*K+3 + 4*(rays A p*cap K d) := by
  by_cases he : 2 ≤ visits s n p
  · obtain ⟨t,k,hr,hg,hv⟩ := trim g he
    have hb := hr.root
    have hf := ray_bound hg (hr.advance true) (reach_push hp _) true (Nat.le_refl _)
      (Nat.le_trans (enter _ _ _) hd)
    have hu := ray_bound hg (hr.advance false) (reach_push hp _) false (Nat.le_refl _)
      (Nat.le_trans (enter _ _ _) hd)
    unfold rays
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · have hb := Nat.mul_le_mul_left (rays A p) (cap_le K d)
    omega

end
end LangtonsAnt.RangePower.Root.Cone
