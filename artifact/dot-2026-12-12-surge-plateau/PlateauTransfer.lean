import PlateauCharge

/-!
# Exact transfer with a clipped multiscale debt

Split at the first available cold column. On a full component
one fork may pay everything; otherwise charge just the disappearing
prefixes for the current scale, descending to the previous one.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Profile (line line_point line_mul line_add)
noncomputable section

variable {u v : Int → Nat} {k j M a n : Nat} {l : Int}

theorem unpack (u v : Int → Nat) (l : Int) (n M j a : Nat) :
    line l n (debt u v M (j+1) a) =
      2^(j+1)*line l n (debt u v M j a) + 2^j*line l n (fee u v M (j+1) a) := by
  change line l n (fun x => 2^(j+1)*debt u v M j a x + 2^j*fee u v M (j+1) a x) = _
  rw [line_add,line_mul,line_mul]

theorem Face.run (f : Face u v k M) (hj : j≤k)
    (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hh : ∀ x : Int, l≤x → x<l+n → a≤u x) :
    2^M * line l n (award j u a) ≤
      2^M * line l n (award j v a) + line l n (debt u v M j a) := by
  induction j with
  | zero =>
    rcases f.pass hj hl hr hh with hf|ht
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (ceiling _ hh) hf))
        (Nat.le_add_right _ _)
    · exact ht
  | succ j ih =>
    rcases f.pass hj hl hr hh with hf|ht
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (ceiling _ hh) hf))
        (Nat.le_add_right _ _)
    have hc := Nat.add_le_add (Nat.mul_le_mul_left (2^(j+1)) (ih (by omega)))
      (Nat.mul_le_mul_left (2^j) ht)
    rw [Nat.mul_add,Nat.mul_add (2^j)] at hc
    rw [expand,expand,unpack,Nat.mul_add,Nat.mul_add (2^M) (2^(j+1)*_),
      Nat.mul_left_comm (2^M) (2^(j+1)),Nat.mul_left_comm (2^M) (2^j),
      Nat.mul_left_comm (2^M) (2^(j+1)),Nat.mul_left_comm (2^M) (2^j)]
    omega

theorem Face.transfer (f : Face u v k M) (hl : u (l-1)<a) (hr : u (l+n)<a) :
    2^M * line l n (award k u a) ≤
      2^M * line l n (award k v a) + line l n (debt u v M k a) := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases he : ∃ x : Int, l≤x ∧ x<l+n ∧ u x<a
    · obtain ⟨x,hx,ht,hc⟩ := he
      have hv := Nat.lt_of_le_of_lt (f.down _) hc
      have h₁ := ih (x-l).toNat (by omega) hl (by rwa [show l+↑(x-l).toNat=x by omega])
      have h₂ := ih (l+n-(x+1)).toNat (by omega) (l:=x+1)
        (by rwa [show x+1-1=x by omega])
        (by rwa [show x+1+↑(l+n-(x+1)).toNat=l+n by omega])
      rw [line_point (award k u a) hx ht,line_point (award k v a) hx ht,
        line_point (debt u v M k a) hx ht,absent hc,absent hv,
        Nat.add_zero,Nat.add_zero,Nat.mul_add,Nat.mul_add (2^M)]
      omega
    · exact f.run (Nat.le_refl _) hl hr (fun z hz hr =>
        Nat.le_of_not_gt (fun hc => he ⟨z,hz,hr,hc⟩))

end
end LangtonsAnt.RangePower.Surge.Plateau
