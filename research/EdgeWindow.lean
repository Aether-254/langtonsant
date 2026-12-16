import EdgeFlow

/-! Apply the two edge balances in a finite rectangle in (x,x+y)
coordinates. Only the indicated columns have to be initially white. -/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip

variable {s : State} {p q : Point} {A B Y : Int} {H d : Nat}

structure Window (s : State) (A B Y : Int) (H : Nat) : Prop where
  west : s.pos.1 < A
  white : ∀ p : Point, A ≤ p.1 → p.1 ≤ B → s.board p=false
  span : ∀ i, A ≤ (run s i).pos.1 → (run s i).pos.1 ≤ B →
    Y ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ Y+H

def quota : Nat → Bool → Nat
  | 0,u => credit false u
  | d+1,u => 3*quota d (!u) + credit false u

def vert (up : Bool) := if up then Direction.north else Direction.south
def hor (up : Bool) := if up then Direction.east else Direction.west
def depth (up : Bool) (Y : Int) (H : Nat) (p : Point) :=
  if up then Y+H-weight p else weight p-Y

private theorem advance (s : State) (p : Point) (u : Bool) (Y : Int) (H : Nat)
    (r : Direction) (hr : r=vert u ∨ r=hor u) :
    p.1-1 ≤ (move p r).1 ∧ (move p r).1 ≤ p.1+1 ∧
    depth u Y H (move p r) = depth u Y H p - 1 ∧
    upperColor s (move p r) = !upperColor s p := by
  have ha : 0 ≤ axisParity s ∧ axisParity s < 2 := by unfold axisParity;omega
  rcases hr with rfl|rfl <;> cases u <;>
    by_cases h : (p.1+p.2)%2=axisParity s <;>
    simp [depth,upperColor,vert,hor,move,weight,h] <;> omega

private theorem turn_back (p : Point) (u : Bool) :
    move (move p (vert u)) (vert (!u)) = p ∧ move (move p (hor u)) (hor (!u)) = p := by
  cases u <;> simp [vert,hor,move] <;> omega

theorem Window.edge (w : Window s A B Y H) (u : Bool) (d : Nat) (p : Point) (n : Nat)
    (hl : A+d+1 ≤ p.1) (hr : p.1+d+1 ≤ B) (hd : depth u Y H p ≤ d) :
    count s p (move p (vert (!u))) n ≤ quota d (upperColor s p) ∧
    count s p (move p (hor (!u))) n ≤ quota d (upperColor s p) := by
  induction d generalizing p n
  all_goals
    have h₀ : s.pos ≠ p := by intro he;have := w.west;rw [he] at this;omega
    have hw := w.white p (by omega) (by omega)
    have charge :
        let v := count s p (move p (vert u)) (n+1)
        let x := count s p (move p (hor u)) (n+1)
        let a := credit false (upperColor s p)
        count s p (move p (vert (!u))) n ≤ v+2*x+a ∧
        count s p (move p (hor (!u))) n ≤ 2*v+x+a := by
      cases u
      · simpa [hw,vert,hor] using lower_charge h₀ n
      · simpa [hw,vert,hor] using upper_charge h₀ n
    dsimp only at charge
  case zero =>
      have h (r : Direction) (h : r=vert u ∨ r=hor u) :
          count s p (move p r) (n+1)=0 := by
        obtain ⟨hx,hx',hh,_⟩ := advance s p u Y H r h
        rw [symmetric]
        apply absent
        rintro ⟨i,hi⟩
        have ht := w.span i (by rw [hi];omega) (by rw [hi];omega)
        rw [hi] at ht
        unfold depth at hh hd
        cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at hh hd <;> omega
      have := h _ (.inl rfl)
      have := h _ (.inr rfl)
      rw [quota]
      omega
  case succ d ih =>
      obtain ⟨hx,hx',hh,ha⟩ := advance s p u Y H _ (.inl rfl)
      obtain ⟨hy,hy',hk,hb⟩ := advance s p u Y H _ (.inr rfl)
      have hv := (ih _ (n+1) (by omega) (by omega) (by omega : depth u Y H (move p (vert u)) ≤ d)).1
      have he := (ih _ (n+1) (by omega) (by omega) (by omega : depth u Y H (move p (hor u)) ≤ d)).2
      rw [(turn_back p u).1,ha,symmetric] at hv
      rw [(turn_back p u).2,hb,symmetric] at he
      rw [quota]
      omega

#print axioms Window.edge
end LangtonsAnt.Oblique.Flow
