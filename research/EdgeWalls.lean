import EdgeWindow
import EdgeSound
import Symmetry

/-! Move the triangle estimate to either wall of a finite window. -/
namespace LangtonsAnt.Oblique.Flow
open Roof

variable {s : State} {p : Point} {A B Y : Int} {H n d K fuel : Nat} {C : Credit}

theorem count_half (s : State) (p q : Point) (n : Nat) :
    count (rotateState .south s) (rotatePoint .south p) (rotatePoint .south q) n =
    count s p q n := by
  have he (u v : Point) : rotatePoint .south u = rotatePoint .south v ↔ u = v := by
    simp [rotatePoint,Prod.ext_iff]
  have h (t : Nat) : uses (rotateState .south s) (rotatePoint .south p)
      (rotatePoint .south q) t = uses s p q t := by
    simp only [uses,rotate_run]
    simp only [rotateState,he]
  simp only [count,h]

theorem axis_half (s : State) : axisParity (rotateState .south s) = axisParity s := by
  obtain ⟨b,p,r⟩ := s
  cases r <;> simp [axisParity,weight,rotateState,rotatePoint,rotateDir,
    Direction.horizontal,Direction.right] <;> omega

theorem Window.top (w : Window s A B Y H) (hl : A ≤ p.1) (hr : p.1+d+1 ≤ B)
    (hd : weight p+d=Y+H) : Fresh s p d := by
  refine ⟨?_,?_,?_⟩
  · have := w.west
    unfold inside rel
    omega
  · intro q h
    simp only [inside,rel,weight] at h
    exact w.white _ (by omega) (by omega)
  · intro i h
    simp only [above,rel,weight] at h
    have := (w.span i (by omega) (by omega)).2
    unfold weight at this hd
    omega

theorem Window.bottom (w : Window s A B Y H) (hl : A+d+1 ≤ p.1) (hr : p.1 ≤ B)
    (hd : weight p=Y+d) : Fresh (rotateState .south s) (rotatePoint .south p) d := by
  refine ⟨?_,?_,?_⟩
  · have := w.west
    simp only [inside,rel,weight,rotateState,rotatePoint]
    omega
  · intro q h
    simp only [inside,rel,weight,rotatePoint] at h
    exact w.white (rotatePoint .south q) (by simp only [rotatePoint];omega)
      (by simp only [rotatePoint];omega)
  · intro i h
    rw [rotate_run] at h
    simp only [above,rel,weight,rotateState,rotatePoint] at h
    have := (w.span i (by omega) (by omega)).1
    unfold weight at this hd
    omega

theorem Window.high (w : Window s A B Y H) (hs : Safe d K fuel C)
    (ha : (Y+H+1)%2 = axisParity s) (hl : A ≤ p.1) (hr : p.1+d+1 ≤ B)
    (hd : weight p+d=Y+H) (u : Bool) (n : Nat) :
    count s p (move p (horizontal u)) n ≤ K :=
  hs.edge (w.top hl hr hd) (by omega) u n

theorem Window.low (w : Window s A B Y H) (hs : Safe d K fuel C)
    (ha : (Y-1)%2 = axisParity s) (hl : A+d+1 ≤ p.1) (hr : p.1 ≤ B)
    (hd : weight p=Y+d) (n : Nat) : count s p (move p .east) n ≤ K := by
  rw [←count_half,rotatePoint_move]
  apply hs.edge (w.bottom hl hr hd) _ true
  rw [axis_half]
  simp only [weight,rotatePoint] at hd ⊢
  omega

/-- A depth-d certificate also controls the next layer, by completing
the turn at the source before charging its two outward edges. -/
theorem Window.high_next (w : Window s A B Y H) (hs : Safe d K fuel C)
    (ha : (Y+H+1)%2 = axisParity s) (hl : A ≤ p.1) (hr : p.1+d+2 ≤ B)
    (hd : weight p+d+1=Y+H) (n : Nat) : count s p (move p .west) n ≤ 3*K+1 := by
  have h₀ : s.pos ≠ p := by intro he;have := w.west;rw [he] at this;omega
  have hv := w.high hs ha (p:=move p .north) (by simp only [move];omega)
    (by simp only [move];omega) (by simp only [move,weight] at hd ⊢;omega) false (n+1)
  have hx := w.high hs ha (p:=move p .east) (by simp only [move];omega)
    (by simp only [move];omega) (by simp only [move,weight] at hd ⊢;omega) true (n+1)
  rw [show move (move p .north) (horizontal false) = p by simp [move,horizontal],
    symmetric] at hv
  rw [show move (move p .east) (horizontal true) = p by simp [move,horizontal],
    symmetric] at hx
  have := (upper_charge h₀ n).2
  unfold credit at this
  split at this <;> omega

#print axioms Window.high
#print axioms Window.low
#print axioms Window.high_next
end LangtonsAnt.Oblique.Flow
