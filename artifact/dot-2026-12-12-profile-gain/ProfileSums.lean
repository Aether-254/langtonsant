import PowerRange

/-!
# Integer segments and height sums for the hot profile
-/

namespace LangtonsAnt.RangePower.Profile

def line (l : Int) : Nat → (Int → Nat) → Nat
  | 0, _ => 0
  | n+1, f => line l n f + f (l+n)

def levels : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | h+1, f => levels h f + f (h+1)

variable {l p : Int} {n m h : Nat} {f g : Int → Nat}

theorem line_mono (h : ∀ x : Int, l ≤ x → x < l+n → f x ≤ g x) :
    line l n f ≤ line l n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [line,line]
    exact Nat.add_le_add (ih (fun x hx hi => h x hx (by omega)))
      (h _ (by omega) (by omega))

theorem line_eq (h : ∀ x : Int, l ≤ x → x < l+n → f x = g x) :
    line l n f = line l n g := Nat.le_antisymm
  (line_mono (fun x hx hi => Nat.le_of_eq (h x hx hi)))
  (line_mono (fun x hx hi => Nat.le_of_eq (h x hx hi).symm))

theorem line_const (l : Int) (n c : Nat) : line l n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [line]
  | succ n ih => rw [line,ih,Nat.succ_mul]

theorem line_add (l : Int) (n : Nat) (f g : Int → Nat) :
    line l n (fun x => f x + g x) = line l n f + line l n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,ih,line,line];omega

theorem line_mul (l : Int) (n c : Nat) (f : Int → Nat) :
    line l n (fun x => c * f x) = c * line l n f := by
  induction n with
  | zero => simp [line]
  | succ n ih => rw [line,ih,line,Nat.mul_add]

theorem line_cut (l : Int) (n m : Nat) (f : Int → Nat) :
    line l (n+m) f = line l n f + line (l+n) m f := by
  induction m with
  | zero => simp [line]
  | succ m ih =>
    rw [← Nat.add_assoc,line,ih,line.eq_2 (l+n)]
    rw [show l+↑(n+m) = l+n+m by omega];omega

theorem line_point (f : Int → Nat) (hp : l ≤ p) (he : p < l+n) :
    line l n f = line l (p-l).toNat f + f p +
      line (p+1) (l+n-(p+1)).toNat f := by
  let i := (p-l).toNat
  let j := (l+n-(p+1)).toNat
  have hi : l+i=p := by unfold i;omega
  have hj : i+1+j=n := by unfold i j;omega
  have hh := line_cut l (i+1) j f
  rw [hj,line.eq_2,hi,show l+↑(i+1)=p+1 by omega] at hh
  exact hh

theorem line_sub (f : Int → Nat) (hp : l ≤ p) (he : p+m ≤ l+n) :
    line p m f ≤ line l n f := by
  let i := (p-l).toNat
  have hi : l+i=p ∧ i+m≤n := by unfold i;omega
  have h₁ := line_cut l i m f
  have h₂ := line_cut l (i+m) (n-(i+m)) f
  rw [hi.1] at h₁
  rw [Nat.add_sub_of_le hi.2] at h₂
  omega

theorem line_zero (h : ∀ x : Int, l ≤ x → x < l+n → f x = 0) : line l n f=0 := by
  rw [line_eq (g:=fun _ => 0) h,line_const,Nat.mul_zero]

theorem line_low (f : Int → Nat) {p : Int} (hp : l ≤ p) (he : p+m ≤ l+n)
    (h : ∀ x : Int, p ≤ x → x < p+m → 1 ≤ f x) : m ≤ line l n f := by
  have hu := line_mono (l:=p) (n:=m) (f:=fun _ => 1) h
  rw [line_const,Nat.mul_one] at hu
  exact Nat.le_trans hu (line_sub f hp he)

theorem levels_mono {f g : Nat → Nat} (hc : ∀ i, 0 < i → i ≤ h → f i ≤ g i) :
    levels h f ≤ levels h g := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [levels,levels]
    exact Nat.add_le_add (ih (fun i hi he => hc i hi (by omega)))
      (hc _ (by omega) (by omega))

theorem levels_const (h c : Nat) : levels h (fun _ => c) = h*c := by
  induction h with
  | zero => simp [levels]
  | succ h ih => rw [levels,ih,Nat.succ_mul]

theorem levels_add (h : Nat) (f g : Nat → Nat) :
    levels h (fun i => f i + g i) = levels h f + levels h g := by
  induction h with
  | zero => rfl
  | succ h ih => rw [levels,ih,levels,levels];omega

theorem levels_mul (h c : Nat) (f : Nat → Nat) :
    levels h (fun i => c * f i) = c * levels h f := by
  induction h with
  | zero => simp [levels]
  | succ h ih => rw [levels,ih,levels,Nat.mul_add]

theorem columns (l : Int) (n h : Nat) (f : Nat → Int → Nat) :
    levels h (fun i => line l n (f i)) = line l n (fun x => levels h (fun i => f i x)) := by
  induction h with
  | zero => simp [levels,line_const]
  | succ h ih =>
    simp only [levels]
    rw [ih,←line_add]

end LangtonsAnt.RangePower.Profile
