import ShiftWall
import ShiftCut

/-!
# Absolute occupation beneath a diagonal wall

A forward cone decreasing one unit of available height at each
edge has port price at most (3^w−1)/2. The two initial arms then
give a pointwise bound of 2·3^w+1. No lower wall is needed.
-/

namespace LangtonsAnt.RangePower.Root.Shift
open Cone
open Patch (Guard)
noncomputable section

variable {A : List Point} {s : State} {n w : Nat} {p : Point}

def headroom (A : List Point) (p : Point) (w : Nat) :=
  ∀ z ∈ A, weight z < weight p + w

theorem headroom.advance (h : headroom A p (w+1)) (a : Bool) :
    headroom A (push a p) w := by
  intro z hz
  have := h z hz
  cases a <;> simp [weight,push] at this ⊢ <;> omega

theorem port_price (g : Guard s n A 0) (hr : Cone.Ready s n p) (hp : reach A p)
    (hf : headroom A p w) (a : Bool) : 2*arm s n a p + 1 ≤ 3^w := by
  induction w generalizing p a with
  | zero =>
    have ht : p ∉ A := by
      intro h
      have := hf p h
      omega
    have hh := Nat.le_trans (arm_le _ _ _ a) (g _ (hp.resolve_left ht))
    rw [Nat.pow_zero];omega
  | succ w ih =>
    rcases hp with hp|hp
    · have hs := ih (hr.advance a) (reach_push hp _) (hf.advance a) a
      have hu := ih (hr.advance (!a)) (reach_push hp _) (hf.advance (!a)) (!a)
      have hx := hr.cross a
      rw [Nat.pow_succ]
      omega
    · have hh := Nat.le_trans (arm_le _ _ _ a) (g _ hp)
      have he := Nat.pow_pos (n:=w+1) (by decide : 0<3)
      omega

def price (w : Nat) := 2*3^w+1

theorem diagonal (h : ∀ i, i<n → weight (run s i).pos ≤ weight p+w) :
    visits s n p ≤ price w := by
  unfold price
  by_cases hv : 2≤visits s n p
  · have hp := mem_sites (show 0<visits s n p by omega)
    have g : Guard s n (sites s n) 0 := by
      intro q hq
      exact Nat.le_of_not_gt (fun h => hq.1 (mem_sites h))
    have hf : headroom (sites s n) p (w+1) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Mouth.Pocket.Ten.Track.seen_mem.mp hz
      unfold Mouth.Pocket.Ten.trace
      have := h i hi
      omega
    obtain ⟨t,k,hr,hg,he⟩ := trim g hv
    have hs := port_price hg (hr.advance true) (reach_push hp _) (hf.advance true) true
    have hu := port_price hg (hr.advance false) (reach_push hp _) (hf.advance false) false
    have := hr.root
    omega
  · omega

end
end LangtonsAnt.RangePower.Root.Shift
