import PlateauBank

/-!
# Charging only those boundary sites that can actually disappear
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Profile (line levels line_add line_mul line_low line_mono first first_le
  first_full first_cold first_survives loss drops)
open Rate (slack tax)
noncomputable section

def fee (u v : Int → Nat) (M j a : Nat) (x : Int) :=
  2^M*loss (clip j (u x-v x)) u v a x + tax u v M (slack j) j a x

def debt (u v : Int → Nat) (M : Nat) : Nat → Nat → Int → Nat
  | 0,a,x => fee u v M 0 a x
  | j+1,a,x => 2^(j+1)*debt u v M j a x + 2^j*fee u v M (j+1) a x

variable {u v : Int → Nat} {k j M a n H : Nat} {l x : Int}

theorem Face.limit (f : Face u v k M) (hv : v x<a)
    (ht : u x ≤ a+radius j+slack j) (he : first (span j) u a x ≠ 0) :
    loss (clip j (u x-v x)) u v a x=1 := by
  unfold first at he
  split at he
  · rename_i hh
    obtain ⟨hu,z,hz,hl,hc⟩ := hh
    unfold loss
    apply ite_eq_left
    refine ⟨hv,hu,?_⟩
    unfold clip
    split
    · omega
    · rename_i hd
      have := f.shelf (R:=span j) (by omega) hz hl
      omega
  · contradiction

theorem Face.pass (f : Face u v k M) (hj : j≤k)
    (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hh : ∀ x : Int, l≤x → x<l+n → a≤u x) :
    prize j ≤ line l n (award j v a) ∨
    2^M*line l n (first (span j) u a) ≤
      2^M*line l n (first (span j) v a) + line l n (fee u v M j a) := by
  by_cases he : ∃ x : Int, l≤x ∧ x<l+n ∧ v x<a ∧ a+radius j+slack j+1≤u x
  · obtain ⟨x,hx,hu,hv,hd⟩ := he
    let P := f.localPermit hj 0
    rcases P.splitPay j (Nat.le_refl _) l n a x hl hr hx hu hv hd with hf|ht
    · exact Or.inl (P.fork_credit hl hx hu hv hf)
    · have hp : line l n (P.tax j a) ≤ line l n (fee u v M j a) :=
        line_mono (fun _ _ _ => Nat.le_add_left _ _)
      exact Or.inr (Nat.le_trans (Nat.mul_le_mul_left _ (first_full _ hh)) (by omega))
  right
  rw [←line_mul,←line_mul,←line_add]
  apply line_mono
  intro x hx hu
  by_cases hv : a≤v x
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (first_survives f.down hv _))
      (Nat.le_add_right _ _)
  by_cases hp : first (span j) u a x=0
  · rw [hp,Nat.mul_zero]
    exact Nat.zero_le _
  have ht : u x≤a+radius j+slack j :=
    Nat.le_of_not_gt (fun hw => he ⟨x,hx,hu,by omega,hw⟩)
  have hg := Nat.mul_le_mul_left (2^M) (first_le (span j) u a x)
  rw [fee,f.limit (by omega) ht hp]
  omega

end
end LangtonsAnt.RangePower.Surge.Plateau
