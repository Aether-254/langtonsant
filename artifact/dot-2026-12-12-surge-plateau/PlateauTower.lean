import PlateauBudget

/-!
# Telescoping a sharper profile budget

The earlier tower supplies the geometric hypotheses. Introduce
the transfer constant as an explicit parameter rather than using
the older scale-dependent fee.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Profile (line line_mono hit row grid drops box)
open Patch (Guard)
open Rate (skyline cost)
noncomputable section

variable {U : Int → Int → Nat} {A : List Point} {k J C D H B : Nat} {x y l : Int} {n : Nat}
variable (T : Tower U A k J C D H)
variable (pay : ∀ (l : Int) (n : Nat) (y : Int), U y (l-1)=0 → U y (l+n)=0 →
  potential l n H k (U y) ≤ potential l n H k (U (y+1)) +
    B * span k * line l n (drops (U y) (U (y+1))))

include T pay in
theorem rise (hl : ∀ z, U z (l-1)=0) (hr : ∀ z, U z (l+n)=0)
    (y : Int) (d : Nat) :
    potential l n H k (U y) ≤ potential l n H k (U (y+d)) +
      B * span k * line y d (row (future A y) l n) := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    have hh := pay l n (y+d) (hl _) (hr _)
    have hd : line l n (drops (U (y+d)) (U (y+d+1))) ≤ row (future A y) l n (y+d) := by
      apply line_mono
      intro w _ _
      unfold drops hit
      split
      · rename_i he
        have hm : (w,y+d) ∈ future A y :=
          List.mem_filter.mpr ⟨T.charge _ _ he,by simp;omega⟩
        rw [ite_eq_left hm];omega
      · exact Nat.zero_le _
    have hu := Nat.mul_le_mul_left (B * span k) hd
    rw [show y+↑(d+1)=y+d+1 by omega,line,Nat.mul_add]
    omega

include T pay in
theorem depth (hh : H+span k ≤ U y x) :
    H * 2^k ≤ B * (future A y).length := by
  obtain ⟨r,_,hb⟩ := box A
  obtain ⟨z,hz,hp⟩ := T.source y x (by have := span_pos k;omega)
  obtain ⟨hx,he,_⟩ := hb (x,z) hp
  simp only at hx he
  let l := -r
  let m := (r+span k+1-l).toNat
  let d := (r+1-y).toNat
  have hl : ∀ w, U w (l-1)=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,_,ha⟩ := T.source _ _ hv
    have := (hb (l-1,q) ha).1
    dsimp only [l] at this;omega
  have hu : ∀ w, U w (l+m)=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,_,ha⟩ := T.source _ _ hv
    have := (hb (l+m,q) ha).2.1
    dsimp only [m,l] at this;omega
  have ht : ∀ w, U (y+d) w=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,hq,ha⟩ := T.source _ _ hv
    have := (hb (w,q) ha).2.2
    dsimp only at this
    unfold d at hq;omega
  have hi := initial (l:=l) (n:=m) (p:=x) hx (by unfold m l;omega) (hl y) hh (T.slope _)
  have hs := rise T pay hl hu y d
  rw [terminal (fun x _ _ => ht x),Nat.zero_add] at hs
  have hf := Nat.le_trans hi (Nat.le_trans hs
    (Nat.mul_le_mul_left _ (grid (future A y) l y m d)))
  unfold prize at hf
  rw [←Nat.mul_assoc,Nat.mul_right_comm B (span k)] at hf
  exact Nat.le_of_mul_le_mul_right hf (span_pos k)

theorem heavy {s : State} {K : Nat}
    (g : Guard s n A K) (hk : 0<K) (hp : (x,y)∈A)
    (hv : cost A K k y (H+span k) < visits s n (x,y)) :
    H*2^k ≤ 16 * (future A y).length := by
  let t := Rate.tower g hk k (H+span k) H
  apply depth t _ (Rate.start (Nat.le_refl _) (Int.le_refl _) hp hv)
  intro l m z hl hr
  exact (face g hk _ _ z).budget hl hr

end
end LangtonsAnt.RangePower.Surge.Plateau
