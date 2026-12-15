import PlateauFace

/-!
# Scale-local permissions; a plateau behind a deep drop

At a drop greater than twice a scale radius R, the new profile
is low throughout the preceding R columns. Horizontal extension
therefore makes the old profile almost flat to the left. Below
its top level the disappearing site cannot be among the first
R sites of the old superlevel component.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Rate (base_pos exact_base slack RunRight stretch)
noncomputable section

variable {u v : Int → Nat} {k j M t d m R : Nat} {x z : Int}

theorem power (hd : d≤Rate.base k^m) :
    64*d*Rate.base k^t ≤ Rate.base k^(t+m+1) := by
  have hb : 64≤Rate.base k := by
    rw [exact_base]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [Nat.pow_succ,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hd))
  exact Nat.le_of_eq (by ac_rfl)

theorem Along.run (h : Along u v k) (hj : j≤k) : RunRight u v j := by
  intro l hl t e x r hx hr hn he i hi
  have hs : span l*2^e ≤ Rate.base k^(slack j+e) :=
    Nat.le_trans (stretch hl e)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hj 6)) _)
  have move (d : Nat) (hd : d≤i) (hd' : x+d≤r) : t+slack j≤u (x+d) := by
    have hh : 64*d*Rate.base k^t ≤ Rate.base k^(u x) := by
      rw [he,show t+slack j+1+e=t+(slack j+e)+1 by omega]
      exact power (Nat.le_trans hd (Nat.le_trans (Nat.le_of_lt hi) hs))
    have hb := h x t d (hn _ (Int.le_refl _) hx) (by omega) hh
      (fun a ha => hn (x+a) (by omega) (by omega))
    omega
  have hu : x+i<r := by
    apply Int.lt_of_not_ge
    intro ht
    have hh := move (r-x).toNat (by omega) (by omega)
    rw [show x+↑(r-x).toNat=r by omega] at hh
    omega
  exact ⟨hu,move i (Nat.le_refl _) (Int.le_of_lt hu)⟩

theorem Face.shelf (f : Face u v k M) (hh : v x+2*R < u x)
    (hz : x-R ≤ z) (he : z<x) : u x ≤ u z+1 := by
  let d := (x-z).toNat
  have hd : d≤R := by unfold d;omega
  have ht : d ≤ Rate.base k^R := Nat.le_trans hd
    (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by
        rw [exact_base]
        have := Nat.pow_pos (n:=k) (by decide : 0<2)
        omega) _))
  have hc := Nat.le_trans (power (t:=v x+R) ht)
    (Nat.pow_le_pow_right (base_pos _) (by omega : v x+R+R+1≤u x))
  have ha := f.left (-x) (v x+R) d (by simp;omega) (by simp;omega)
    (by simp only [Int.neg_neg];exact hc) (by
      intro i hi
      dsimp only
      have hs := f.slope (-(-x+i)) x
      omega)
  dsimp only at ha
  rw [Int.neg_neg,show -(-x+↑d)=z by unfold d;omega] at ha
  exact ha

def Face.localPermit (f : Face u v k M) (hj : j≤k) (H : Nat) :
    Permit u v j (slack j) 4 (2^M) H where
  tax := Rate.tax _ _ M (slack j)
  down := f.down
  slope := f.slope
  price := fun _ _ _ => Rate.price (f.bound _) _ _ _ _
  splitPay := fun _ h _ _ _ _ hl hr hx he _ hh =>
    Rate.split_pay (f.right.run hj) (f.left.run hj) f.bound h hl hr hx he hh

end
end LangtonsAnt.RangePower.Surge.Plateau
