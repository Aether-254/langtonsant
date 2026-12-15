import VaultPartner

/-!
# Eliminating the extra end reserve of a projected clock

The original fit test charges the exit prices and an additional
four ticks. In fact every active timestamp is already at least
four ticks before the end of the charged interval. The gap proof
therefore goes through with the exact bill.
-/
namespace LangtonsAnt.RankPorts.Vault
namespace Window
variable (w : Window)

def Covered (H : Nat) := bill w.price w.live ≤ H

theorem covered_iff (H : Nat) : w.Covered H ↔ w.Fits (H+4) := by
  rw [Covered,w.cost,Fits]
  omega

private theorem advance {i : Nat} (hi : i ∈ w.live) (hj : w.next i ∈ w.live) :
    w.raw (w.next i)=w.raw i+1 := by
  have hp := (w.mem.mp hi).1
  have hs := (w.mem.mp hj).2
  have hk : w.next i ≠ w.cut := by intro h;rw [h,w.seam] at hs;contradiction
  have := w.cut_lt
  unfold raw
  by_cases h : i+1<w.period
  · have hn : w.next i=i+1 := Nat.mod_eq_of_lt h
    rw [hn] at hk ⊢
    split <;> split <;> omega
  · have hn : w.next i=0 := by
      rw [next,show i+1=w.period by omega,Nat.mod_self]
    rw [hn] at hk ⊢
    split <;> split <;> omega

theorem last_reserve {i : Nat} (hi : i ∈ w.live) :
    w.stamp i+4 ≤ bill w.price w.live := by
  have hinj : ∀ a ∈ w.live, ∀ b ∈ w.live, w.raw a=w.raw b → a=b := by
    intro a ha b hb hh
    have := (w.mem.mp ha).1
    have := (w.mem.mp hb).1
    unfold raw at hh
    split at hh <;> split at hh <;> omega
  have hstep (j : Nat) (hj : j ∈ w.live) :
      4 ≤ w.price j ∨ (w.price j=1 ∧ ∃ k ∈ w.live, w.raw k=w.raw j+1) := by
    unfold price
    split
    next h =>
      have hk : w.next j ∈ w.live :=
        w.mem.mpr ⟨Nat.mod_lt _ (Nat.zero_lt_of_lt w.cut_lt),h⟩
      exact .inr ⟨rfl,_,hk,w.advance hj hk⟩
    next => exact .inl (Nat.le_refl _)
  have ht := tick_gap (l:=w.live) (List.nodup_range.filter _) hinj hstep hi
    (Nat.le_refl 4) (Nat.le_refl (w.raw i+4))
  exact Nat.le_trans ht (tick_le _ _ _ _)

theorem covered_gap {H : Nat} (ht : w.Covered H) (f g : Nat → Int) {i j : Nat}
    (hi : i ∈ w.live) (hj : j ∈ w.live) (hg : g i=g j)
    (hs : (i : Int) - w.period*f i + 4 ≤ j - (w.period : Int)*f j) :
    w.clock H f g i + 4 ≤ w.clock H f g j := by
  by_cases h : w.height f j < w.height f i
  · have he := Int.mul_le_mul_of_nonneg_left
      (show (w.height f j : Int)-38+1 ≤ w.height f i-38 by omega)
      (show (0 : Int) ≤ H by omega)
    rw [Int.mul_add,Int.mul_one] at he
    have := Nat.le_trans (w.last_reserve hi) ht
    unfold clock
    rw [hg]
    omega
  · have hh := w.gap ((w.covered_iff H).mp ht) f g hi hj hg hs
    unfold clock at hh ⊢
    rw [Int.natCast_add,Int.add_mul,Int.add_mul] at hh
    omega

theorem small_covered {H : Nat} (ht : w.Covered H) (hh : H ≤ 148)
    (f g : Nat → Int) {i : Nat} (hr : w.height f i ≤ 76)
    (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.clock H f g i ∧ w.clock H f g i ≤ 6000 := by
  have h₁ := Int.mul_le_mul_of_nonneg_left
    (show (w.height f i : Int)-38 ≤ 38 by omega) (show (0 : Int) ≤ H by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (show (-38 : Int) ≤ (w.height f i : Int)-38 by omega) (show (0 : Int) ≤ H by omega)
  have := w.stamp_le ((w.covered_iff _).mp ht) i
  unfold clock
  omega

end Window

namespace Wall
variable (w : Wall)

theorem exact_budget (hd : 0<w.depth) {H : Nat} :
    w.window.Covered H ↔ 2*(w.charge w.depth+w.window.exits) ≤ H := by
  rw [Window.covered_iff,w.fits_iff hd]
  omega

theorem height_of_budget {f : Nat → Int} (hf : w.Partner f)
    (hcycle : f w.period=f 0+1) (hd : 0<w.depth)
    {H : Nat} (ht : w.window.Covered H) (i : Nat) :
    2*(w.window.height f i+w.window.exits) ≤ H := by
  have := w.height_le_charge hf hcycle i
  rw [w.exact_budget hd] at ht
  omega

end Wall
end LangtonsAnt.RankPorts.Vault
