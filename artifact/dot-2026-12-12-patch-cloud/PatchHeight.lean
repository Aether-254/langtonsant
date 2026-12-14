import PatchBeam

/-!
# A hot profile stopped at the patch boundary
-/

namespace LangtonsAnt.RangePower.Patch
open Profile (Fall radix radix_pos top top_le top_ge top_member)
noncomputable section

def limit (A : List Point) (K i : Nat) := radix A.length ^ i * K

def height (s : State) (n : Nat) (A : List Point) (K H : Nat) (y x : Int) :=
  top (fun i => ∃ z : Int, y≤z ∧ (x,z) ∈ A ∧ limit A K i < visits s n (x,z)) H

variable {s : State} {n K H i : Nat} {A : List Point} {x y z : Int}

theorem limit_ge (A : List Point) (K i : Nat) : K ≤ limit A K i :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (radix_pos _))

theorem height_le (s : State) (n : Nat) (A : List Point) (K H : Nat) (y x : Int) :
    height s n A K H y x ≤ H := top_le _ _

theorem start (hi : i ≤ H) (hz : y ≤ z) (hp : (x,z) ∈ A)
    (hv : limit A K i < visits s n (x,z)) : i ≤ height s n A K H y x :=
  top_ge hi ⟨z,hz,hp,hv⟩

theorem source (h : 0 < i) (hi : i ≤ height s n A K H y x) :
    ∃ z : Int, y≤z ∧ (x,z) ∈ A ∧ limit A K i < visits s n (x,z) := by
  obtain ⟨z,hz,hp,hv⟩ := top_member (Nat.lt_of_lt_of_le h hi)
  exact ⟨z,hz,hp,Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (radix_pos _) hi)) hv⟩

theorem change_mem (h : height s n A K H (y+1) x < height s n A K H y x) :
    (x,y) ∈ A := by
  obtain ⟨z,hz,hp,hv⟩ := source (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.le_refl _)
  by_cases he : y+1 ≤ z
  · exact False.elim (Nat.not_lt_of_ge (start (height_le _ _ _ _ _ _ _) he hp hv) h)
  rwa [show z=y by omega] at hp

theorem cold (s : State) (n H K : Nat)
    (hc : ∀ z : Int, y≤z → (x,z) ∉ A) : height s n A K H y x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hh
  obtain ⟨z,hz,hp,_⟩ := source hh (Nat.le_refl _)
  exact hc z hz hp

private theorem height_down (s : State) (n : Nat) (A : List Point) (K H : Nat) (y x : Int) :
    height s n A K H (y+1) x ≤ height s n A K H y x := by
  by_cases h : 0 < height s n A K H (y+1) x
  · obtain ⟨z,hz,hp,hv⟩ := source h (Nat.le_refl _)
    exact start (height_le _ _ _ _ _ _ _) (by omega) hp hv
  · omega

private theorem threshold (h : i+1 ≤ height s n A K H y x) :
    ∃ z : Int, y≤z ∧ (x,z) ∈ A ∧ radix A.length * limit A K i < visits s n (x,z) := by
  obtain ⟨z,hz,hp,hv⟩ := source (by omega) h
  unfold limit at hv
  rw [Nat.pow_succ,Nat.mul_comm _ (radix A.length),Nat.mul_assoc] at hv
  exact ⟨z,hz,hp,hv⟩

theorem Guard.slope (g : Guard s n A K) (hk : 0<K) (H : Nat) (y x w : Int) :
    height s n A K H y x ≤ height s n A K H y w + (x-w).natAbs := by
  let u := height s n A K H y
  suffices aux : ∀ d : Nat, ∀ p : Int, (p-w).natAbs ≤ d → u p ≤ u w + d from
    aux _ _ (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro p hp
    rw [show p=w by omega];omega
  | succ d ih =>
    intro p hp
    by_cases he : p=w
    · rw [he];omega
    by_cases hn : 0 < u p
    · let i := u p-1
      have hi : i+1 ≤ u p := by unfold i;omega
      have ht : i ≤ H := Nat.le_trans (Nat.le_trans (Nat.le_succ _) hi)
        (height_le _ _ _ _ _ _ _)
      obtain ⟨z,hz,hm,hv⟩ := threshold hi
      have hL := limit_ge A K i
      by_cases hl : p<w
      · obtain ⟨q,hq,ha,hh⟩ := (g.beside hm hL (by omega) hv).1
        have hs : i ≤ u (p+1) := start ht (by omega) ha hh
        have := ih (p+1) (by omega)
        unfold i at hs
        omega
      · obtain ⟨q,hq,ha,hh⟩ := g.west hm hL (by omega) hv
        have hs : i ≤ u (p-1) := start ht (by omega) ha hh
        have := ih (p-1) (by omega)
        unfold i at hs
        omega
    · omega

theorem Guard.fall (g : Guard s n A K) (hk : 0<K) (H : Nat) (y : Int) :
    Fall (height s n A K H y) (height s n A K H (y+1)) := by
  refine ⟨height_down _ _ _ _ _ _,g.slope hk H (y+1),?_⟩
  intro x i hi
  have ht := Nat.le_trans hi (height_le _ _ _ _ _ _ _)
  have he : i≤H := by omega
  obtain ⟨z,hz,hm,hv⟩ := threshold hi
  have hL := limit_ge A K i
  have h₀ : 0 < limit A K i := by omega
  by_cases hq : y+1≤z
  · have hg : i ≤ height s n A K H (y+1) x :=
      start he hq hm (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (radix_pos _)) hv)
    exact ⟨x,x,Int.le_refl _,Int.le_refl _,hg,hg,fun p h₁ h₂ => by
      rw [show p=x by omega];omega⟩
  rw [show z=y by omega] at hm hv
  obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := g.left hm hL h₀ hv
  obtain ⟨q,hq₁,hq₂,hq₃,hq₄⟩ := g.right hm hL h₀ hv
  refine ⟨p,q,hp₁,hq₁,start he (Int.le_refl _) hp₂ hp₃,
    start he (Int.le_refl _) hq₂ hq₃,?_⟩
  intro w hl hr
  have h : (w,y) ∈ A ∧ limit A K i < visits s n (w,y) :=
    if hx : w≤x then hp₄ w hl hx else hq₄ w (by omega) hr
  exact start he (Int.le_refl _) h.1 h.2

end
end LangtonsAnt.RangePower.Patch
