import SlabBase

/-!
# Local propagation along a side

The high endpoint for the axial current is chosen from the same slab.
Thus no visits outside these rows count toward the averaging budget.
Multiple layers require increasing the endpoint search length; span
bounds the total displacement, and scale bounds both span and the
loss in the visit estimate.
-/

namespace LangtonsAnt.Mouth.Local
open DiagonalStrip (visitTimes)
noncomputable section

variable {X Y : Int} {s : State} {n W H d k K : Nat}

def scale (d k : Nat) := (32*k)^(2^d)

def span : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k => 4*k + span d (32*(k*k))

theorem scale_succ (d k : Nat) : scale (d+1) k = scale d (32*(k*k)) := by
  unfold scale
  rw [Nat.pow_succ,Nat.mul_comm (2^d),Nat.pow_mul,Nat.pow_two,
    Nat.mul_assoc 32 k (32*k),Nat.mul_left_comm k 32 k]

theorem span_le (d : Nat) (hk : 0<k) : span d k + k ≤ scale d k := by
  induction d generalizing k with
  | zero => simp [scale,span]; omega
  | succ d ih =>
    have := Nat.le_mul_of_pos_right k hk
    have := ih (k:=32*(k*k)) (by omega)
    rw [span,scale_succ]
    omega

theorem scale_le (d : Nat) (hk : 0<k) : 32*k ≤ scale d k := by
  have := Nat.pow_le_pow_right (show 0<32*k by omega) (show 1≤2^d from Nat.pow_pos (by decide))
  simpa only [scale,Nat.pow_one] using this

private theorem east (s : State) (x y : Int) (n : Nat) :
    (visitTimes (rotateState .east s) (x,y) n).length =
      (visitTimes s (-y,x) n).length := by
  unfold visitTimes
  congr 2
  funext i
  rw [rotate_run]
  simp [rotateState,rotatePoint,Prod.ext_iff,And.comm,
    show -(run s i).pos.1=y ↔ (run s i).pos.1 = -y by omega]

theorem push {p : Point} {C : Nat} (hk : 0<k) (hc : 8*k≤C)
    (hy : Y≤p.2) (hh : p.2+↑(4*k)≤Y+H)
    (hs : ∀ y : Int, p.2≤y → y<p.2+↑(4*k) →
      32*(k*k)*((visitTimes s (p.1-1,y) n).length+4) ≤ slab Y H s n+C) :
    k*((visitTimes s p n).length+4) ≤ slab Y H s n+C := by
  let A := slab Y H s n
  let D := 32*(k*k)
  let B := (A+C)/D
  have hd : 0<D := Nat.mul_pos (by decide) (Nat.mul_pos hk hk)
  obtain ⟨i,hi,he⟩ := light s n (d:=4*k) (by omega) hy hh
  let v := (visitTimes s (p.1,p.2+i) n).length
  have h₀ : 4*(k*v)≤A := by rw [←Nat.mul_assoc]; exact he
  have h₁ : 32*(k*(k*B))≤A+C := by
    rw [←Nat.mul_assoc k k,←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have h₂ := AxialCurrent.row_bound (s:=rotateState .east s) (p:=(p.2,-p.1)) (n:=n)
    (d:=i) (K:=v) (B:=B) (by simp only [east,Int.neg_neg]; exact Nat.le_refl _) (by
      intro x hx hx'
      simp only [east,show -(-p.1+1)=p.1-1 by omega]
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm]
      exact hs x hx (by simp only at hx'; omega))
  have ha := (AxialCurrent.port_axes (rotateState .east s) (p.2,-p.1) n).1
  rw [east,Int.neg_neg] at ha
  have hb := Nat.mul_le_mul_right (2*B) (Nat.le_of_lt hi)
  rw [Nat.mul_assoc,Nat.mul_left_comm k 2] at hb
  have hm : (visitTimes s p n).length ≤ 2*v + 16*(k*B) := by
    change _ = (visitTimes s p n).length at ha
    omega
  have ht := Nat.mul_le_mul_left k hm
  rw [Nat.mul_add,Nat.mul_left_comm k 2,Nat.mul_left_comm k 16] at ht
  rw [Nat.mul_add]
  change _ ≤ A+C
  omega

theorem side (hK : leaks X Y W H s n ≤ K)
    (hk : 0<k) (p : Point) (hx : p.1<X+d)
    (hy : Y≤p.2) (hh : p.2+↑(span d k)<Y+H) :
    k*((visitTimes s p n).length+4) ≤ slab Y H s n + scale d k*(K+1) := by
  induction d generalizing k p with
  | zero =>
    have he : (visitTimes s p n).length ≤ K := by
      rw [visits_eq]
      refine Nat.le_trans (tally_mono ?_ s n) hK
      intro q h
      subst q
      exact ⟨⟨hy,by omega⟩,Or.inl (by omega)⟩
    have := Nat.mul_le_mul_left k he
    simp only [scale,Nat.pow_zero,Nat.pow_one,Nat.mul_succ,Nat.mul_assoc]
    omega
  | succ d ih =>
    refine push hk ?_ hy ?_ ?_
    · have := scale_le (d+1) hk
      rw [Nat.mul_succ]
      omega
    · rw [span] at hh
      omega
    intro y h₀ h₁
    rw [scale_succ]
    rw [span] at hh
    exact ih (k:=32*(k*k)) (Nat.mul_pos (by decide) (Nat.mul_pos hk hk)) (p.1-1,y)
      (by simp; omega) (by simp; omega) (by simp; omega)

end
end LangtonsAnt.Mouth.Local
