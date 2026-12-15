import SurgeSpan

/-!
# Transfer can tolerate occasional missing witnesses

Each erased point with large height excess either splits the run or
pays for the new capped-length term by a separate charge. The charge
may be gathered from an entire block of profile changes.
-/

namespace LangtonsAnt.RangePower.Surge
open Profile (line levels high first first_le first_full first_survives first_cold
  line_add line_mul line_mono line_low line_point loss drops)
noncomputable section

def Fork (v : Int → Nat) (l : Int) (n a r : Nat) (x : Int) : Prop :=
  ∃ p q : Int, l≤p ∧ p≤x ∧ x≤q ∧ q<l+n ∧ a+r≤v p ∧ a+r≤v q

/-- D is a common denominator for all prices; H is the number of
levels tested. J additional levels may be charged as shallow.
C bounds the extra charge per change site at each scale. -/
structure Permit (u v : Int → Nat) (k J C D H : Nat) where
  tax : Nat → Nat → Int → Nat
  down : ∀ x, v x ≤ u x
  slope : ∀ p q, v p ≤ v q + (p-q).natAbs
  price : ∀ j≤k, ∀ x, levels H (fun a => tax j a x) ≤ D*C*drops u v x
  splitPay : ∀ j≤k, ∀ (l : Int) (n a : Nat) (x : Int),
    u (l-1)<a → u (l+n)<a → l≤x → x<l+n → v x<a →
    a+radius j+J+1≤u x →
    Fork v l n a (radius j) x ∨ D*span j ≤ line l n (tax j a)

namespace Permit
variable {u v : Int → Nat} {k J C D H a n j : Nat} {l x : Int}
variable (P : Permit u v k J C D H)

def fee (j a : Nat) (x : Int) := D*loss (radius j + J) u v a x + P.tax j a x

def debt : Nat → Nat → Int → Nat
  | 0,a,x => P.fee 0 a x
  | i+1,a,x => 2^(i+1)*debt i a x + 2^i*P.fee (i+1) a x

theorem unpack (j n a : Nat) (l : Int) :
    line l n (P.debt (j+1) a) =
      2^(j+1)*line l n (P.debt j a) + 2^j*line l n (P.fee (j+1) a) := by
  change line l n (fun x => 2^(j+1)*P.debt j a x + 2^j*P.fee (j+1) a x) = _
  rw [line_add,line_mul,line_mul]

include P in
theorem fork_credit (hl : u (l-1)<a) (hx : l≤x) (he : x<l+n) (hv : v x<a)
    (hf : Fork v l n a (radius j) x) : prize j ≤ line l n (award j v a) := by
  obtain ⟨p,q,hp,hi,hr,hq,ht,hu⟩ := hf
  have hc := Nat.lt_of_le_of_lt (P.down _) hl
  cases j with
  | zero =>
    simp only [radius,Nat.add_zero] at ht
    apply filled 0 hc
    have hi' : p+↑(span 0)≤l+n := by change p+↑(1:Nat)≤l+n;omega
    apply line_low (high v a) hp hi'
    intro z hz hz'
    change z<p+↑(1:Nat) at hz'
    rw [show z=p by omega,high,ite_eq_left ht];omega
  | succ j =>
    simp only [radius] at ht hu
    have hp' := P.slope p x
    have hq' := P.slope q x
    have h₁ : prize j ≤ line l (x-l).toNat (award j v a) := by
      apply filled j hc
      apply line_low (high v a) (p:=p) hp (by omega)
      intro z hz hz'
      have := P.slope p z
      rw [high,ite_eq_left (by omega)];omega
    have h₂ : prize j ≤ line (x+1) (l+n-(x+1)).toNat (award j v a) := by
      apply filled j (by rwa [show x+1-1=x by omega])
      apply line_low (high v a) (p:=q+1-span j) _ (by omega)
      · intro z hz hz'
        have := P.slope q z
        rw [high,ite_eq_left (by omega)];omega
      · omega
    have ht' := line_point (award j v a) hx he
    rw [twice,expand]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (by omega : prize j + prize j ≤ line l n (award j v a)))
      (Nat.le_add_right _ _)

theorem shallow (hs : ¬∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+radius j+J+1≤u x) :
    D*line l n (first (span j) u a) ≤
      D*line l n (first (span j) v a) + line l n (P.fee j a) := by
  rw [←line_mul,←line_mul,←line_add]
  apply line_mono
  intro x hx he
  by_cases hv : a≤v x
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (first_survives P.down hv _))
      (Nat.le_add_right _ _)
  by_cases hu : a≤u x
  · have h : u x ≤ a+(radius j+J) :=
      Nat.le_of_not_gt (fun ht => hs ⟨x,hx,he,by omega,by omega⟩)
    have hh := Nat.mul_le_mul_left D (first_le (span j) u a x)
    rw [fee,loss,ite_eq_left ⟨by omega,hu,h⟩]
    omega
  rw [first_cold (by omega : u x<a),Nat.mul_zero]
  exact Nat.zero_le _

theorem pass (hj : j≤k) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hh : ∀ x : Int, l≤x → x<l+n → a≤u x) :
    prize j ≤ line l n (award j v a) ∨
    D*line l n (first (span j) u a) ≤
      D*line l n (first (span j) v a) + line l n (P.fee j a) := by
  by_cases he : ∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+radius j+J+1≤u x
  · obtain ⟨x,hx,hu,hv,hd⟩ := he
    rcases P.splitPay j hj l n a x hl hr hx hu hv hd with hf | ht
    · exact Or.inl (P.fork_credit hl hx hu hv hf)
    · have hp : line l n (P.tax j a) ≤ line l n (P.fee j a) :=
        line_mono (fun _ _ _ => Nat.le_add_left _ _)
      exact Or.inr (Nat.le_trans (Nat.mul_le_mul_left _ (first_full _ hh)) (by omega))
  · exact Or.inr (P.shallow he)

end Permit
end
end LangtonsAnt.RangePower.Surge
