import ConeQuarter

/-!
# Rectangular port budget

At a forward port one straight continuation and two transverse
continuations suffice. Both move a step closer to a boundary.
The axes are oriented; a transverse step exchanges their roles.
-/

namespace LangtonsAnt.RangePower.Root.Shift
open Cone
open Patch (Guard)
noncomputable section

def wall : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | _+1,0,_ => 0
  | _+1,_+1,0 => 0
  | k+1,x+1,y+1 => wall k x (y+1) + 2*wall k y (x+1) + 1

def Fits (A : List Point) (p : Point) (a : Bool) (x y : Nat) :=
  ∀ z ∈ A, if a then z.1 < p.1+x ∧ z.2 < p.2+y else z.2 < p.2+x ∧ z.1 < p.1+y

variable {A : List Point} {p : Point} {a : Bool} {s : State} {k n x y : Nat}

theorem Fits.straight (h : Fits A p a (x+1) y) :
    Fits A (push a p) a x y := by
  intro z hz
  have := h z hz
  cases a <;> simp [push] at this ⊢ <;> omega

theorem Fits.turn (h : Fits A p a x (y+1)) :
    Fits A (push (!a) p) (!a) y x := by
  intro z hz
  have := h z hz
  cases a <;> simp [push] at this ⊢ <;> omega

theorem cap (g : Guard s n A 0) (hr : Ready s n p) (hp : reach A p)
    (hf : Fits A p a x y) (hk : x+y≤k) : arm s n a p ≤ wall k x y := by
  induction k generalizing a p x y with
  | zero =>
    have ht : p ∉ A := by
      intro h
      have := hf p h
      split at this <;> omega
    exact Nat.le_trans (Nat.le_trans (arm_le _ _ _ _) (g _ (hp.resolve_left ht))) (Nat.zero_le _)
  | succ k ih =>
    rcases hp with hp|hp
    · have ht : 0<x ∧ 0<y := by
        have := hf p hp
        split at this <;> omega
      cases x with
      | zero => omega
      | succ x =>
        cases y with
        | zero => omega
        | succ y =>
          have hs := ih (hr.advance a) (reach_push hp _) hf.straight (by omega)
          have hu := ih (hr.advance (!a)) (reach_push hp _) hf.turn (by omega)
          have hx := hr.cross a
          rw [wall]
          omega
    · exact Nat.le_trans (Nat.le_trans (arm_le _ _ _ _) (g _ hp)) (Nat.zero_le _)

/-- The root and its two forward boundaries need no west/south hypotheses. -/
theorem rectangle (g : Guard s n A 0) (hp : p ∈ A)
    (hf : ∀ z ∈ A, z.1 ≤ p.1+x ∧ z.2 ≤ p.2+y) :
    visits s n p ≤ 2*wall (x+y+1) x (y+1) + 2*wall (x+y+1) y (x+1) + 3 := by
  by_cases hv : 2 ≤ visits s n p
  · obtain ⟨t,m,hr,hg,he⟩ := trim g hv
    have hb := hr.root
    have hf' : Fits A p true (x+1) (y+1) := by
      intro z hz
      have := hf z hz
      simp only [↓reduceIte]
      omega
    have hs := cap (k:=x+y+1) hg (hr.advance true) (reach_push hp _) hf'.straight (by omega)
    have hu := cap (k:=x+y+1) hg (hr.advance false) (reach_push hp _) hf'.turn (by omega)
    simp only [Bool.not_true] at hu
    omega
  · omega

theorem corner (s : State) (n : Nat) (p : Point)
    (hf : ∀ z ∈ sites s n, z.1 ≤ p.1+x ∧ z.2 ≤ p.2+y) :
    visits s n p ≤ 2*wall (x+y+1) x (y+1) + 2*wall (x+y+1) y (x+1) + 3 := by
  have g : Guard s n (sites s n) 0 := by
    intro q hq
    exact Nat.le_of_not_gt (fun hv => hq.1 (mem_sites hv))
  by_cases h : 0 < visits s n p
  · exact rectangle g (mem_sites h) hf
  · omega

end
end LangtonsAnt.RangePower.Root.Shift
