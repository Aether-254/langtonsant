import PowerVisits

/-!
# Long and short moves

To propagate a large visit count in a monotone direction, either advance
L units at a cost of 4, or make a strict transverse advance at a cost of
16L. The additive-current estimate along each row is essential here.
-/

namespace LangtonsAnt.RangePower
open AxialCurrent (port port_axes port_adjacent row_step)
noncomputable section

variable {s : State} {x y : Int} {n L B : Nat}

private theorem west (h : ∀ j : Nat, j < L → visits s n (x+j,y+1) ≤ B) :
    port s (x,y) .west n ≤ port s (x+L,y) .west n + (2*B+7)*L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ht := ih (fun j hj => h j (by omega))
    have hr := row_step s (x+L,y) n
    have hh := h L (by omega)
    simp only [move] at hr
    unfold visits at hh
    rw [Nat.mul_succ,show x+↑(L+1)=x+L+1 by omega]
    omega

private theorem row (h : ∀ j : Nat, j < L → visits s n (x+j,y+1) ≤ B) :
    visits s n (x,y) ≤ 2 * visits s n (x+L,y) + (4*B+14)*L := by
  cases L with
  | zero => simp;omega
  | succ L =>
    have hw := west h
    have hw' := west (s:=s) (n:=n) (x:=x+1) (y:=y) (L:=L) (B:=B)
      (fun j hj => by rw [show x+1+j=x+↑(j+1) by omega];exact h (j+1) (by omega))
    rw [show x+1+L=x+↑(L+1) by omega] at hw'
    have h₁ := (port_axes s (x,y) n).1
    have h₂ := (port_axes s (x+↑(L+1),y) n).1
    have he := port_adjacent s (x,y) .east n
    simp only [move,AxialCurrent.opp] at he
    unfold visits
    rw [Nat.mul_succ] at hw ⊢
    rw [show 4*B+14=2*(2*B+7) by omega,Nat.mul_assoc 2 (2*B+7) L]
    omega

theorem row_jump (hL : 0 < L) (h : 64*L < visits s n (x,y)) :
    visits s n (x,y) ≤ 4*visits s n (x+L,y) ∨
      ∃ j : Nat, j < L ∧ visits s n (x,y) ≤ 16*L*visits s n (x+j,y+1) := by
  by_cases hn : ∃ j : Nat, j < L ∧ visits s n (x,y) ≤ 16*L*visits s n (x+j,y+1)
  · exact Or.inr hn
  left
  let B := visits s n (x,y) / (16*L)
  have hb : ∀ j : Nat, j < L → visits s n (x+j,y+1) ≤ B := by
    intro j hj
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 16*L)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_of_not_ge (fun he => hn ⟨j,hj,he⟩))
  have hm : 16*L*B ≤ visits s n (x,y) := Nat.mul_div_le _ _
  rw [Nat.mul_assoc,Nat.mul_comm L B] at hm
  have hr := row hb
  rw [Nat.add_mul,Nat.mul_assoc] at hr
  omega

theorem col_jump (hL : 0 < L) (h : 64*L < visits s n (x,y)) :
    visits s n (x,y) ≤ 4*visits s n (x,y+L) ∨
      ∃ j : Nat, j < L ∧ visits s n (x,y) ≤ 16*L*visits s n (x+1,y+j) := by
  rw [← swap_visits] at h
  rcases row_jump hL h with hd | ⟨j,hj,hd⟩
  · left; rwa [swap_visits,swap_visits] at hd
  · right; exact ⟨j,hj,by rwa [swap_visits,swap_visits] at hd⟩

def Forward (p q : Point) := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def Rise (vertical : Bool) (p q : Point) :=
  Forward p q ∧ if vertical then p.2 < q.2 else p.1 < q.1

theorem jump (vertical : Bool) (p : Point) (hL : 0 < L) (h : 64*L < visits s n p) :
    (∃ q, Forward p q ∧ weight q = weight p + L ∧ visits s n p ≤ 4*visits s n q) ∨
      (∃ q, Rise vertical p q ∧ visits s n p ≤ 16*L*visits s n q) := by
  obtain ⟨x,y⟩ := p
  cases vertical with
  | true =>
    rcases row_jump hL h with hd | ⟨j,_,hd⟩
    · exact Or.inl ⟨_,by simp [Forward];omega,by simp [weight];omega,hd⟩
    · exact Or.inr ⟨_,by simp [Rise,Forward];omega,hd⟩
  | false =>
    rcases col_jump hL h with hd | ⟨j,_,hd⟩
    · exact Or.inl ⟨_,by simp [Forward];omega,by simp [weight];omega,hd⟩
    · exact Or.inr ⟨_,by simp [Rise,Forward];omega,hd⟩

end
end LangtonsAnt.RangePower
