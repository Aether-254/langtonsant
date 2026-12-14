import PeakRow

/-!
# A locally frequent site pays an upper neighbor

This is a finite-interval result. A site of frequency above 1/L
forces frequency above 1/(32 L²) at a site on the next row *within
2L columns*. No assumption on the remainder of the next row is used.
-/
namespace LangtonsAnt.Occupation

private theorem price {s : State} {y : Int} {n w : Nat}
    (k : Nat) (x : Int)
    (h : ∀ i < k, n < w * hits s (x+i) y n) :
    k * (n+1) ≤ w * eastMass s x y n := by
  induction k generalizing x with
  | zero => rw [Nat.zero_mul];exact Nat.zero_le _
  | succ k ih =>
    have ht : n < w * hits s x y n := by simpa using h 0 (by omega)
    have he := ih (x+1) (by
      intro i hi
      rw [show x+1+i=x+((i+1 : Nat) : Int) by omega]
      exact h (i+1) (by omega))
    rw [← mass_step, Nat.mul_add w, Nat.succ_mul k]
    omega

private theorem cold (s : State) (x y : Int) (n : Nat) {w : Nat} (hw : 0 < w) :
    ∃ i < w, w * hits s (x+i) y n ≤ n := by
  apply Classical.byContradiction
  intro hn
  have hh := price (n := n) (s := s) (y := y) (w := w) w x
    (fun i hi => Nat.lt_of_not_ge fun he => hn ⟨i,hi,he⟩)
  have he := Nat.mul_le_mul_left w (eastMass_le s x y n)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

private theorem loss {a b u v w n : Nat} (h : a ≤ b+2*(u+v)+6)
    (hu : 32*w*u ≤ n) (hv : 32*w*v ≤ n) (hn : 48*w ≤ n) :
    4*w*a ≤ 4*w*b+n := by
  have ht := Nat.mul_le_mul_left (4*w) h
  simp only [Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm w 2,
    Nat.mul_comm w 6] at ht hu hv ⊢
  omega

private theorem drop {s : State} {n L : Nat} {x y : Int}
    (hn : 48*(L*L) ≤ n) (k : Nat)
    (h : ∀ i ≤ k, 32*(L*L)*hits s (x+i) (y+1) n ≤ n) :
    4*(L*L)*hits s x y n ≤ 4*(L*L)*hits s (x+k) y n + k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hx : x+k+1 = x+((k+1 : Nat) : Int) := by omega
    have hs := slope s (x+k) y n
    rw [hx] at hs
    have he := loss hs (h k (by omega)) (h (k+1) (by omega)) hn
    rw [Nat.succ_mul k]
    omega

theorem hot_step {s : State} {n L : Nat} {x y : Int}
    (hh : n < L*hits s x y n) (hn : 48*(L*L) ≤ n) :
    ∃ i < 2*L, n < 32*(L*L)*hits s (x+i) (y+1) n := by
  have hl : 0 < L := Nat.pos_of_ne_zero fun he => by rw [he,Nat.zero_mul] at hh;omega
  obtain ⟨i,hi,hm⟩ := cold s x y n (show 0 < 2*L by omega)
  apply Classical.byContradiction
  intro hb
  have hd := drop (s := s) (x := x) (y := y) hn i
    (fun j hj => Nat.le_of_not_gt fun he => hb ⟨j,by omega,he⟩)
  have he := Nat.mul_le_mul_right n (Nat.le_of_lt hi)
  have hc := Nat.mul_le_mul_left (2*L) hm
  have hw := Nat.mul_lt_mul_of_pos_left hh (show 0 < 4*L by omega)
  simp only [Nat.mul_assoc, Nat.mul_left_comm L 2] at he hd hc hw
  omega

end LangtonsAnt.Occupation
