import AxialNineReplay

namespace LangtonsAnt.AxialNine

def horizontal (e : Bool) : Direction := if e then .east else .west
def vertical (u : Bool) : Direction := if u then .north else .south
def shift (n : Nat) (u : Bool) := if u then n+1 else n-1

private theorem shift_int {n : Nat} (h : 0<n) (u : Bool) :
    (shift n u : Int) = (n:Int) + if u then 1 else -1 := by
  cases u <;> simp [shift] <;> omega

private theorem vertical_dx (u : Bool) : dx (vertical u) = 0 := by cases u <;> rfl
private theorem vertical_dy (u : Bool) :
    dy (vertical u) = if u then 1 else -1 := by cases u <;> rfl
private theorem horizontal_dx (e : Bool) :
    dx (horizontal e) = if e then 1 else -1 := by cases e <;> rfl
private theorem horizontal_dy (e : Bool) : dy (horizontal e) = 0 := by cases e <;> rfl
private theorem turn_h (c e : Bool) :
    turn c (horizontal e) = vertical (c == e) := by cases c <;> cases e <;> rfl
private theorem turn_v (c u : Bool) :
    turn c (vertical u) = horizontal (c != u) := by cases c <;> cases u <;> rfl

private def wall (h : Nat) : Prop := h=0 ∨ 9<h
private instance wallDec (h : Nat) : Decidable (wall h) := inferInstanceAs (Decidable (h=0 ∨ 9<h))

private theorem wall_iff (h : Nat) : wall h ↔ (h:Int)-1 < 0 ∨ 8 < (h:Int)-1 := by
  unfold wall
  omega

def paired : Nat → Nat → Nat → Nat → Bool → Exit
  | k,b,X,H,e =>
    if X=0 then .west b else if 11<X then .bad else if wall H then .wall else
      match k with
      | 0 => .bad
      | k+1 =>
        let a := 9*(X-1)
        let i := a+(H-1)
        let u := b.testBit i == e
        let M := shift H u
        if wall M then .wall else
          let j := a+(M-1)
          let r := b.testBit j != u
          paired k (b ^^^ (1<<<i) ^^^ (1<<<j)) (shift X r) M r

theorem paired_exact (k b X H : Nat) (e : Bool) :
    paired k b X H e = exit (2*k+1) b ((X:Int)-1) ((H:Int)-1) (horizontal e) := by
  induction k generalizing b X H e with
  | zero =>
    unfold paired
    change _ = exit 1 _ _ _ _
    rw [exit]
    by_cases hx : X=0
    · rw [ite_eq_left hx,ite_eq_left (by omega : (X:Int)-1<0)]
    rw [ite_eq_right hx,ite_eq_right (by omega : ¬(X:Int)-1<0)]
    by_cases hX : 11<X
    · rw [ite_eq_left hX,ite_eq_left (by omega : 11≤(X:Int)-1)]
    rw [ite_eq_right hX,ite_eq_right (by omega : ¬11≤(X:Int)-1)]
    by_cases hh : wall H
    · rw [ite_eq_left hh,ite_eq_left ((wall_iff H).1 hh)]
    rw [ite_eq_right hh,ite_eq_right (mt (wall_iff H).2 hh)]
    rfl
  | succ k ih =>
    unfold paired
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,exit]
    by_cases hx : X=0
    · rw [ite_eq_left hx,ite_eq_left (by omega : (X:Int)-1<0)]
    rw [ite_eq_right hx,ite_eq_right (by omega : ¬(X:Int)-1<0)]
    by_cases hX : 11<X
    · rw [ite_eq_left hX,ite_eq_left (by omega : 11≤(X:Int)-1)]
    rw [ite_eq_right hX,ite_eq_right (by omega : ¬11≤(X:Int)-1)]
    by_cases hh : wall H
    · rw [ite_eq_left hh,ite_eq_left ((wall_iff H).1 hh)]
    rw [ite_eq_right hh,ite_eq_right (mt (wall_iff H).2 hh)]
    have hH : 0<H := by unfold wall at hh; omega
    let a := 9*(X-1)
    let i := a+(H-1)
    let u := b.testBit i == e
    let M := shift H u
    have hi : idx ((X:Int)-1) ((H:Int)-1)=i := by dsimp [idx,i,a]; omega
    simp only [hi,turn_h,vertical_dx,Int.add_zero]
    rw [←show u=(b.testBit i == e) from rfl]
    have hm : (H:Int)-1+dy (vertical u) = (M:Int)-1 := by
      have := shift_int hH u
      rw [vertical_dy]
      dsimp [M]
      omega
    rw [hm,exit,ite_eq_right (by omega : ¬(X:Int)-1<0),ite_eq_right (by omega : ¬11≤(X:Int)-1)]
    by_cases hM : wall M
    · rw [ite_eq_left hM,ite_eq_left ((wall_iff M).1 hM)]
    rw [ite_eq_right hM,ite_eq_right (mt (wall_iff M).2 hM)]
    let j := a+(M-1)
    let r := b.testBit j != u
    have hj : idx ((X:Int)-1) ((M:Int)-1)=j := by dsimp [idx,j,a]; omega
    have hji : j≠i := by
      intro he
      have h0 : 0<M := by unfold wall at hM; omega
      have h1 : (M:Int)=H := by dsimp [j,i] at he; omega
      have hshift := shift_int hH u
      change (shift H u : Int)=H at h1
      have hu : (if u then (1:Int) else -1) ≠ 0 := by cases u <;> decide
      omega
    have hb : (b ^^^ 2^i).testBit j=b.testBit j := by
      simp [Nat.testBit_xor,Ne.symm hji]
    rw [hj]
    dsimp only
    rw [hb,turn_v]
    rw [←show r=(b.testBit j != u) from rfl]
    have hr := shift_int (show 0<X by omega) r
    rw [horizontal_dx,horizontal_dy,Int.add_zero]
    rw [show (X:Int)-1+(if r then 1 else -1) = (shift X r:Int)-1 by omega]
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using ih (b ^^^ 2^i ^^^ 2^j) (shift X r) M r

def quick (k n : Nat) (rows : Nat → Row) (i : Nat) : Bool :=
  ports.all fun y =>
    match paired k (rows i).b 1 (y+1) true with
    | .bad => false
    | .wall => true
    | .west b =>
      let j := (rows i).returns y
      decide (j<n) && b == (rows j).b

theorem quick_eq (k n : Nat) (rows : Nat → Row) (i : Nat) :
    quick k n rows i = witness (2*k+1) n rows i := by
  unfold quick witness ports
  simp only [paired_exact]
  rfl

theorem launchSafe_of_quick {k n : Nat} {rows : Nat → Row}
    (hn : 0<n) (h0 : (rows 0).b=0) (h : Span (quick k n rows) 0 n) :
    LaunchSafe (fun b => ∃ i<n, (rows i).b=b) := by
  apply launchSafe_of_witness (f:=2*k+1) hn h0
  intro i hi hu
  rw [←quick_eq]
  exact h i hi hu

#print axioms paired_exact
#print axioms launchSafe_of_quick

end LangtonsAnt.AxialNine
