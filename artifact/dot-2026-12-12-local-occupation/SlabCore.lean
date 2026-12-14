import SlabSide

/-!
# Paying for the two side shelves

Project the first m rows to a five-column core. Its exterior count is
controlled by the true W-column exterior count, plus the contribution
of two narrow shelves. Their upper endpoints never leave the slab.
-/

namespace LangtonsAnt.Mouth.Local
open StripRow (view)
noncomputable section

variable {X Y : Int} {s : State} {n W H m d k K L R : Nat}

theorem side_column (hK : leaks X Y W H s n ≤ K) (hk : 0<k)
    (hh : m + span d k ≤ H) (x : Int) (hx : x<X+d) :
    k*tally (column x Y m) s n ≤ m*(slab Y H s n + scale d k*(K+1)) := by
  induction m with
  | zero =>
    rw [tally_empty (f:=column x Y 0) (by intro p; unfold column; omega)]
    omega
  | succ m ih =>
    have hi := ih (by omega)
    have hs := side (d:=d) hK hk (x,Y+m) hx (by simp; omega) (by simp; omega)
    rw [Nat.mul_add] at hs
    rw [column_succ,Nat.mul_add,Nat.succ_mul]
    omega

theorem side_shelf (hK : leaks X Y W H s n ≤ K) (hk : 0<k)
    (hh : m + span d k ≤ H) (hl : L≤d) :
    k*tally (shelf X Y L m) s n ≤ L*(m*(slab Y H s n + scale d k*(K+1))) := by
  induction L with
  | zero =>
    rw [tally_empty (f:=shelf X Y 0 m) (by intro p; unfold shelf; omega)]
    omega
  | succ L ih =>
    have hi := ih (by omega)
    have hc := side_column hK hk hh (X+L) (by omega)
    have ht := Nat.mul_le_mul_left k (tally_le (f:=shelf X Y (L+1) m) (g:=shelf X Y L m)
      (h:=column (X+L) Y m) (by intro p; unfold shelf column; omega) s n)
    rw [Nat.mul_add] at ht
    rw [Nat.succ_mul]
    omega

theorem core (hK : leaks X Y W H s n ≤ K) (hk : 0<k)
    (hh : m + span d k ≤ H) (hl : L≤d) (hr : R≤d) (hw : W≤L+5+R) :
    k*leaks (X+L) Y 5 m s n ≤
      k*K + (L+R)*(m*(slab Y H s n + scale d k*(K+1))) := by
  let right := fun p : Point => shelf (1-X-W) Y R m (-p.1,p.2)
  have ha : leaks (X+L) Y 5 m s n ≤
      leaks X Y W H s n + tally (fun p => shelf X Y L m p ∨ right p) s n := by
    apply tally_le
    intro p
    simp only [zone,beyond,shelf,right]
    omega
  have hb := tally_le (f:=fun p => shelf X Y L m p ∨ right p)
    (g:=shelf X Y L m) (h:=right) (fun p he => he) s n
  have hi := side_shelf hK hk hh hl
  have hj := side_shelf (X:=1-X-W) (Y:=Y) (W:=W) (H:=H)
    (s:=view false false s) (n:=n) (K:=K) (by rw [leaks_mirror]; exact hK) hk hh hr
  rw [slab_mirror,tally_mirror] at hj
  have ht := Nat.mul_le_mul_left k
    (show leaks (X+L) Y 5 m s n ≤ K+tally (shelf X Y L m) s n + tally right s n by omega)
  rw [Nat.mul_add,Nat.mul_add] at ht
  rw [Nat.add_mul]
  unfold right at ht
  omega

end
end LangtonsAnt.Mouth.Local
