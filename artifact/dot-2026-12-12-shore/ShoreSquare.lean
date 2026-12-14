import ShoreReturn

/-! # The middle-row square constraint on two-strand paths -/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal Node
open Light (score)

def squareOK (z : Mode) : List Node → Bool
  | x::y::k::u::xs =>
      ((high z y == high z k) || (lit z (x,y) != lit z (k,u))) &&
      squareOK z (y::k::u::xs)
  | _ => true

namespace Scene
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (A : Scene P r t) (hd : wordDrift P r = (2,-2))
variable {x y z u : Node}

include hd

theorem toggle (h : A.link x y) :
    Light.lane P r (A.phase x) ≠ Light.lane P r (A.phase y) := by
  have h₁ := (A.projection (by rw [hd];exact Int.le_refl _) h).1
  simp only [meter,hd] at h₁
  simp only [Light.lane,hd]
  cases e : high A.z y <;> simp [dx,e] at h₁ <;> omega

theorem paired_link (h : A.link x y) (g : A.link y z)
    (he : high A.z y ≠ high A.z z) :
    score P r (A.phase x)+8 = score P r (A.phase z) := by
  have h₁ := (A.projection (by rw [hd];exact Int.le_refl _) h).2
  have h₂ := (A.projection (by rw [hd];exact Int.le_refl _) g).2
  cases e : high A.z y <;> cases f : high A.z z <;>
    simp [meter,dx,e,f,hd] at h₁ h₂ he <;> omega

theorem two_lane (h : A.link x y) (g : A.link y z) :
    Light.lane P r (A.phase x) = Light.lane P r (A.phase z) := by
  have h₁ := A.toggle hd h
  have h₂ := A.toggle hd g
  simp only [Light.lane,hd] at *
  omega

theorem square_rule (h : A.link x y) (g : A.link y z) (k : A.link z u)
    (he : high A.z y ≠ high A.z z) : lit A.z (x,y) ≠ lit A.z (z,u) := by
  have hl : Light.lane P r (A.middle x) = Light.lane P r (A.middle z) :=
    (Light.lane_vertical (A.lt x) (A.out_axis x)).trans
      ((A.two_lane hd h g).trans (Light.lane_vertical (A.lt z) (A.out_axis z)).symm)
  have eq := A.paired_link hd h g he
  have hc := Shore.switch_color A.word hd (A.middle_lt x) (A.middle_lt z)
    (((A.into x).mp h.1).trans ((A.into z).mp k.1).symm) hl (by
      rw [A.gap_score,A.gap_score];omega)
  rw [A.color h,A.color k]
  simp [hc]

theorem square_path (xs : List Node) (ha : ∀ e ∈ arcs xs, A.link e.1 e.2) :
    squareOK A.z xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        cases zs with
        | nil => rfl
        | cons u us =>
          rw [squareOK]
          refine Bool.and_eq_true_iff.mpr ⟨?_,ih (fun e he => ha e (List.mem_cons_of_mem _ he))⟩
          by_cases he : high A.z y = high A.z z
          · simp [he]
          have hh := A.square_rule hd (x:=x) (y:=y) (z:=z) (u:=u)
            (ha (x,y) (by simp [arcs])) (ha (y,z) (by simp [arcs]))
            (ha (z,u) (by simp [arcs])) he
          simp [hh]

end Scene
end LangtonsAnt.OddTransit.Comet
