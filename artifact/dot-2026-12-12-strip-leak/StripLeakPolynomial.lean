import StripLeakBox

/-!
# A polynomial residence bound for every fixed width W

Any run of n positions in W columns and H rows satisfies

    n ≤ 44 (2H+3)^⌊W/2⌋.

The exact shell expression in StripLeakBox is stronger. This simpler
form records the degree with one constant independent of W and H.
-/

namespace LangtonsAnt.StripFive.Leak
open AxialCurrent (Box)

variable {X B : Int} {s : State} {n W H : Nat}

private theorem one_shell (H d e : Nat) (hd : d+1 ≤ e) :
    H * shell ((H+1)/2) d ≤ 2*(2*H+3)^e := by
  let k := (H+1)/2
  have he := shell_eq k d
  have h₁ := Nat.mul_le_mul_right (shell k d) (show H≤2*k by dsimp [k]; omega)
  rw [Nat.mul_assoc] at h₁
  have h₂ := Nat.pow_le_pow_left (show 4*k+1≤2*H+3 by dsimp [k]; omega) (d+1)
  have h₃ := Nat.pow_le_pow_right (show 0<2*H+3 by omega) hd
  change H * shell k d ≤ _
  omega

theorem allowance_le (W H : Nat) (hw : 5≤W) :
    allowance H ((W-5)/2) ((W-4)/2) ≤ 4*(2*H+3)^((W-2)/2) := by
  rw [allowance,Nat.mul_add]
  have := one_shell H ((W-5)/2) ((W-2)/2) (by omega)
  have := one_shell H ((W-4)/2) ((W-2)/2) (by omega)
  omega

private theorem quadratic (H : Nat) : 24*(H*H/4)+4*H ≤ 2*(2*H+3)^2 := by
  rw [Nat.pow_two]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm H 2 H]
  omega

theorem limit_le (W H : Nat) (hw : 5≤W) :
    limit W H ≤ 44*(2*H+3)^(W/2) := by
  have hq := quadratic H
  unfold limit
  by_cases hs : W=5
  · subst W
    simp only [show (5-5)/2=0 by decide,show 5/2=2 by decide,
      allowance,shell,Nat.add_zero,Nat.mul_zero]
    omega
  have hh := Nat.mul_le_mul (show H-1≤H by omega) (allowance_le W H hw)
  rw [Nat.mul_left_comm H 4] at hh
  have he := Nat.pow_le_pow_right (show 0<2*H+3 by omega)
    (show 2≤(W-2)/2 by omega)
  rw [show W/2=(W-2)/2+1 by omega,Nat.pow_succ',Nat.add_mul,Nat.mul_assoc 2 H]
  omega

private theorem changes (s : State) (hd : s.dir.horizontal=false) :
    (step s).pos.1≠s.pos.1 := by
  cases hs : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,hs,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢ <;> omega

private theorem thin (hb : Box s n X B W H) (hw : W≤1) : n≤2 := by
  by_cases h : 2<n
  · have h₀ : X≤s.pos.1 ∧ s.pos.1<X+W := ⟨(hb 0 (by omega)).1,(hb 0 (by omega)).2.1⟩
    have h₁ : X≤(step s).pos.1 ∧ (step s).pos.1<X+W :=
      ⟨(hb 1 (by omega)).1,(hb 1 (by omega)).2.1⟩
    have h₂ : X≤(step (step s)).pos.1 ∧ (step (step s)).pos.1<X+W :=
      ⟨(hb 2 h).1,(hb 2 h).2.1⟩
    cases hd : s.dir.horizontal with
    | false => have := changes s hd; omega
    | true =>
      have := changes (step s) (by rw [StripFour.heading_step,hd]; rfl)
      omega
  omega

theorem polynomial (hb : Box s n X B W H) :
    n ≤ 44*(2*H+3)^(W/2) := by
  by_cases hw : 5≤W
  · exact Nat.le_trans (duration hb hw) (limit_le W H hw)
  by_cases ht : W≤1
  · have := thin hb ht
    have := Nat.pow_pos (show 0<2*H+3 by omega) (n:=W/2)
    omega
  by_cases hn : 0<n
  · have hH : 0<H := by have := hb 0 hn; omega
    have he := StripFour.rectangle (X:=X) (B:=B) (s:=s) (n:=n) hH
      (fun i hi => by have := hb i hi; omega) (fun i hi => (hb i hi).2.2)
    have := Nat.pow_le_pow_right (show 0<2*H+3 by omega) (show 1≤W/2 by omega)
    rw [Nat.pow_one] at this
    omega
  omega

theorem symmetric (hb : Box s n X B W H) :
    n ≤ min (44*(2*H+3)^(W/2)) (44*(2*W+3)^(H/2)) := by
  have hr : Box (rotateState .east s) n B (1-X-W) H W := by
    intro i hi
    have := hb i hi
    rw [rotate_run]
    simp only [rotateState,rotatePoint]
    omega
  have := polynomial hb
  have := polynomial hr
  omega

end LangtonsAnt.StripFive.Leak
