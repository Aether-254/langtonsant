import ProfileBeam

/-!
# The upper hot profile of a time window

At each column x and lower cutoff y, store the largest index, clipped at H,
whose visit threshold is exceeded at some height z ≥ y. As the cutoff is
raised, a strict change can only occur at a queried site.
-/

namespace LangtonsAnt.RangePower.Profile
open Mouth.Pocket.Ten (rangeSize)
noncomputable section
open scoped Classical

def top (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | h+1 => if P (h+1) then h+1 else top P h

theorem top_le (P : Nat → Prop) (H : Nat) : top P H ≤ H := by
  induction H with
  | zero => exact Nat.le_refl _
  | succ H ih => rw [top];split <;> omega

theorem top_member {P : Nat → Prop} {H : Nat} (h : 0 < top P H) :
    P (top P H) := by
  induction H with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ H ih =>
    rw [top] at h ⊢
    split
    · assumption
    · rename_i hn;rw [ite_eq_right hn] at h;exact ih h

theorem top_ge {P : Nat → Prop} {H i : Nat} (hi : i≤H) (h : P i) :
    i ≤ top P H := by
  induction H with
  | zero => exact hi
  | succ H ih =>
    rw [top]
    split
    · exact hi
    · rename_i hn
      exact ih (by have : i≠H+1 := fun he => hn (he ▸ h);omega)

def apex (s : State) (n H : Nat) (y x : Int) :=
  top (fun i => ∃ z : Int, y ≤ z ∧ radix (rangeSize s n)^i < visits s n (x,z)) H

variable {s : State} {n H i : Nat} {x y z : Int}

theorem apex_ge (hi : i ≤ H) (hz : y ≤ z)
    (hv : radix (rangeSize s n)^i < visits s n (x,z)) : i ≤ apex s n H y x :=
  top_ge hi ⟨z,hz,hv⟩

theorem apex_le (s : State) (n H : Nat) (y x : Int) : apex s n H y x ≤ H :=
  top_le _ _

theorem source (h : 0 < i) (hi : i ≤ apex s n H y x) :
    ∃ z : Int, y ≤ z ∧ radix (rangeSize s n)^i < visits s n (x,z) := by
  obtain ⟨z,hz,hv⟩ := top_member (Nat.lt_of_lt_of_le h hi)
  exact ⟨z,hz,Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (radix_pos _) hi) hv⟩

theorem apex_down (s : State) (n H : Nat) (y x : Int) :
    apex s n H (y+1) x ≤ apex s n H y x := by
  by_cases h : 0 < apex s n H (y+1) x
  · obtain ⟨z,hz,hv⟩ := source h (Nat.le_refl _)
    exact apex_ge (apex_le _ _ _ _ _) (by omega) hv
  · omega

theorem drop_site (h : apex s n H (y+1) x < apex s n H y x) : (x,y) ∈ sites s n := by
  obtain ⟨z,hz,hv⟩ := source (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.le_refl _)
  by_cases he : y+1 ≤ z
  · exact False.elim (Nat.not_lt_of_ge (apex_ge (apex_le _ _ _ _ _) he hv) h)
  rw [show z=y by omega] at hv
  exact mem_sites (Nat.lt_of_le_of_lt (Nat.zero_le _) hv)

private theorem above (h : i+1 ≤ apex s n H y x) :
    ∃ z : Int, y ≤ z ∧ radix (rangeSize s n)*radix (rangeSize s n)^i < visits s n (x,z) := by
  obtain ⟨z,hz,hv⟩ := source (by omega) h
  rw [Nat.pow_succ,Nat.mul_comm] at hv
  exact ⟨z,hz,hv⟩

private theorem pair (s : State) (n H : Nat) (y x : Int) :
    apex s n H y x ≤ apex s n H y (x+1)+1 ∧
      apex s n H y x ≤ apex s n H y (x-1)+1 := by
  let i := apex s n H y x - 1
  by_cases h : 0 < apex s n H y x
  · have hi : i+1 ≤ apex s n H y x := by unfold i;omega
    obtain ⟨z,hz,hv⟩ := above hi
    have ht : i ≤ H := by have := apex_le s n H y x;omega
    have hp := Nat.pow_pos (radix_pos (rangeSize s n)) (n:=i)
    obtain ⟨a,ha,he⟩ := (stored s n).east hp hv
    obtain ⟨b,hb,hw⟩ := (stored s n).west hp hv
    have h₁ := apex_ge ht (Int.le_trans hz ha) he
    have h₂ := apex_ge ht (Int.le_trans hz hb) hw
    unfold i at h₁ h₂
    omega
  · omega

theorem apex_slope (s : State) (n H : Nat) (y x z : Int) :
    apex s n H y x ≤ apex s n H y z + (x-z).natAbs := by
  suffices aux : ∀ d : Nat, ∀ p : Int, (p-z).natAbs ≤ d →
      apex s n H y p ≤ apex s n H y z + d from aux _ _ (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro p hp
    rw [show p=z by omega];omega
  | succ d ih =>
    intro p hp
    have hh := pair s n H y p
    by_cases he : p<z
    · have := ih (p+1) (by omega);omega
    by_cases hg : z<p
    · have := ih (p-1) (by omega);omega
    rw [show p=z by omega];omega

theorem apex_fall (s : State) (n H : Nat) (y : Int) :
    Fall (apex s n H y) (apex s n H (y+1)) := by
  refine ⟨apex_down s n H y,apex_slope s n H (y+1),?_⟩
  intro x i hi
  have ht : i ≤ H := by have := apex_le s n H y x;omega
  obtain ⟨z,hz,hv⟩ := above hi
  by_cases he : y+1 ≤ z
  · have hg : i ≤ apex s n H (y+1) x := by
      rw [Nat.mul_comm,←Nat.pow_succ] at hv
      exact Nat.le_trans (Nat.le_succ _) (apex_ge (Nat.le_trans hi (apex_le _ _ _ _ _)) he hv)
    exact ⟨x,x,Int.le_refl _,Int.le_refl _,hg,hg,fun p h₁ h₂ => by
      rw [show p=x by omega];omega⟩
  rw [show z=y by omega] at hv
  have hp := Nat.pow_pos (radix_pos (rangeSize s n)) (n:=i)
  obtain ⟨p,hp₁,hp₂,hp₃⟩ := (stored s n).left hp hv
  obtain ⟨q,hq₁,hq₂,hq₃⟩ := (stored s n).right hp hv
  refine ⟨p,q,hp₁,hq₁,apex_ge ht (Int.le_refl _) hp₂,apex_ge ht (Int.le_refl _) hq₂,?_⟩
  intro w hl hr
  by_cases hx : w ≤ x
  · exact apex_ge ht (Int.le_refl _) (hp₃ w hl hx)
  · exact apex_ge ht (Int.le_refl _) (hq₃ w (by omega) hr)

end
end LangtonsAnt.RangePower.Profile
