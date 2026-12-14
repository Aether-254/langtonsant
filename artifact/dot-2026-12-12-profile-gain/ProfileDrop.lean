import ProfileCap

/-!
# A deep drop splits the run

If height at x falls by more than a whole scale, surviving witnesses on
both sides of x support two separate high runs. The preceding scales in
these two pieces together already pay the full new-scale cap.
-/

namespace LangtonsAnt.RangePower.Profile
noncomputable section
open scoped Classical

structure Fall (u v : Int → Nat) : Prop where
  down : ∀ x, v x ≤ u x
  slope : ∀ y z, v y ≤ v z + (y-z).natAbs
  beam : ∀ x h, h+1 ≤ u x → ∃ p q : Int, p ≤ x ∧ x ≤ q ∧ h ≤ v p ∧ h ≤ v q ∧
    ∀ z : Int, p ≤ z → z ≤ q → h ≤ u z

def loss (R : Nat) (u v : Int → Nat) (a : Nat) (x : Int) :=
  if v x < a ∧ a ≤ u x ∧ u x ≤ a+R then 1 else 0

def debt : Nat → (Int → Nat) → (Int → Nat) → Nat → Int → Nat
  | 0, u, v, a, x => loss 0 u v a x
  | k+1, u, v, a, x => factor k * debt k u v a x + 2^k * loss (width k) u v a x

variable {u v : Int → Nat} {a R n : Nat} {l x : Int}

theorem debt_line (l : Int) (n k : Nat) (u v : Int → Nat) (a : Nat) :
    line l n (debt (k+1) u v a) = factor k * line l n (debt k u v a) +
      2^k * line l n (loss (width k) u v a) := by
  change line l n (fun x => factor k * debt k u v a x +
    2^k * loss (width k) u v a x) = _
  rw [line_add,line_mul,line_mul]

private theorem contained (h : Fall u v) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hx : l≤x) (he : x<l+n) (hd : a+R+1 ≤ u x) :
    ∃ p q : Int, l ≤ p ∧ p ≤ x ∧ x ≤ q ∧ q < l+n ∧ a+R ≤ v p ∧ a+R ≤ v q := by
  obtain ⟨p,q,hp,hq,h₁,h₂,hu⟩ := h.beam x _ hd
  have h₃ : l ≤ p := by
    apply Int.le_of_not_gt
    intro hc
    have := hu (l-1) (by omega) (by omega)
    omega
  have h₄ : q < l+n := by
    apply Int.lt_of_not_ge
    intro hc
    have := hu (l+n) (by omega) (by omega)
    omega
  exact ⟨p,q,h₃,hp,hq,h₄,h₁,h₂⟩

private theorem deep (h : Fall u v) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hx : l≤x) (he : x<l+n) (hv : v x<a) (k : Nat) (hd : a+width k+1 ≤ u x) :
    cap (k+1) ≤ line l n (credit (k+1) v a) := by
  obtain ⟨p,q,hp,hi,hj,hq,h₁,h₂⟩ := contained h hl hr hx he hd
  have h₃ := h.slope p x
  have h₄ := h.slope q x
  have hw := width_pos k
  have hc : v (l-1)<a := Nat.lt_of_le_of_lt (h.down _) hl
  have ha : cap k ≤ line l (x-l).toNat (credit k v a) := by
    apply credit_large k hc
    apply line_low (p:=p) _ hp (by omega)
    intro z hz hz'
    have := h.slope p z
    rw [high,ite_eq_left (by omega)];omega
  have hb : cap k ≤ line (x+1) (l+n-(x+1)).toNat (credit k v a) := by
    apply credit_large k (by rwa [show x+1-1=x by omega])
    apply line_low (p:=q+1-width k) _ (by omega) (by omega)
    intro z hz hz'
    have := h.slope q z
    rw [high,ite_eq_left (by omega)];omega
  have hu := line_point (credit k v a) hx he
  rw [credit_line,← cap_split]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : cap k + cap k ≤ line l n (credit k v a)))
    (Nat.le_add_right _ _)

private theorem shallow (h : Fall u v) (B : Nat)
    (hs : ¬∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+R+1≤u x) :
    line l n (first B u a) ≤ line l n (first B v a) + line l n (loss R u v a) := by
  rw [←line_add]
  apply line_mono
  intro x hx he
  by_cases hv : a ≤ v x
  · exact Nat.le_trans (first_survives h.down hv B) (Nat.le_add_right _ _)
  by_cases hu : a ≤ u x
  · have hd : u x ≤ a+R := by
      apply Nat.le_of_not_gt
      intro hd
      exact hs ⟨x,hx,he,by omega,by omega⟩
    rw [loss,ite_eq_left ⟨by omega,hu,hd⟩]
    have := first_le B u a x
    omega
  rw [first_cold (by omega : u x<a)]
  omega

private theorem full_run (h : Fall u v) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hf : ∀ x : Int, l ≤ x → x < l+n → a ≤ u x) (k : Nat) :
    line l n (credit k u a) ≤ line l n (credit k v a) + line l n (debt k u v a) := by
  induction k with
  | zero =>
    by_cases hs : ∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+0+1≤u x
    · obtain ⟨x,hx,he,_,hd⟩ := hs
      obtain ⟨p,_,hp,hi,_,_,h₁,_⟩ := contained (R:=0) h hl hr hx he hd
      have hv : v (l-1)<a := Nat.lt_of_le_of_lt (h.down _) hl
      have hh : width 0 ≤ line l n (high v a) := by
        apply line_low (p:=p) _ hp (by change p+↑(1:Nat)≤l+n;omega)
        intro z hz hz'
        change z<p+↑(1:Nat) at hz'
        rw [show z=p by omega,high,ite_eq_left (by omega)];omega
      exact Nat.le_trans (credit_full 0 hf) (Nat.le_trans (credit_large 0 hv hh)
        (Nat.le_add_right _ _))
    · exact shallow h 1 hs
  | succ k ih =>
    by_cases hs : ∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+width k+1≤u x
    · obtain ⟨x,hx,he,hv,hd⟩ := hs
      exact Nat.le_trans (credit_full _ hf) (Nat.le_trans (deep h hl hr hx he hv k hd)
        (Nat.le_add_right _ _))
    · have h₁ := Nat.mul_le_mul_left (factor k) ih
      have h₂ := Nat.mul_le_mul_left (2^k) (shallow h (width (k+1)) hs)
      rw [Nat.mul_add] at h₁ h₂
      rw [credit_line,credit_line,debt_line]
      omega

theorem transfer (h : Fall u v) (hl : u (l-1)<a) (hr : u (l+n)<a) (k : Nat) :
    line l n (credit k u a) ≤ line l n (credit k v a) + line l n (debt k u v a) := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases hc : ∃ p : Int, l≤p ∧ p<l+n ∧ u p<a
    · obtain ⟨p,hp,he,hc⟩ := hc
      have hv := Nat.lt_of_le_of_lt (h.down _) hc
      have h₁ := ih (p-l).toNat (by omega) hl (by rwa [show l+↑(p-l).toNat=p by omega])
      have h₂ := ih (l+n-(p+1)).toNat (by omega) (l:=p+1)
        (by rwa [show p+1-1=p by omega])
        (by rwa [show p+1+↑(l+n-(p+1)).toNat=l+n by omega])
      rw [line_point (credit k u a) hp he,line_point (credit k v a) hp he,
        line_point (debt k u v a) hp he,credit_cold hc,credit_cold hv]
      omega
    · exact full_run h hl hr (fun p hp he => Nat.le_of_not_gt (fun hu => hc ⟨p,hp,he,hu⟩)) k

end
end LangtonsAnt.RangePower.Profile
