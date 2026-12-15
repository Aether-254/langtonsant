import BookTail

/-!
# Strict asymptotic interior rate

A finite affine offset on arbitrary boards implies a strict
uniform improvement in the long-window slope. Here the offset
is supplied by the exact short-window table. This argument does
not evaluate the possibly very large threshold.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Phase (inside outside)

variable {m : Nat}

theorem gain_lt (hm : 0<m) (hu : m≤18) : gain m < width m := by
  have ht : ∀ i : Fin 19, 0<i.val → gain i.val < width i.val := by decide
  exact ht ⟨m,by omega⟩ hm

theorem strict_inside (hc : Verified) (hm : 0<m) (hu : m≤18) :
    Adaptive.Uniform m (width m) (width m-gain m) := by
  have hg := gain_lt hm hu
  apply (Adaptive.affine_iff (by omega : 0<width m-gain m)).mpr
  refine ⟨offset m (gain m) (width m),?_⟩
  intro t A ha n
  rw [exchange,show width m-(width m-gain m)=gain m by omega]
  exact line hc hu ha t n

theorem strict_outside (hc : Verified) (hm : 0<m) (hu : m≤18) :
    ∃ D N : Nat, 0<D ∧ ∀ s A, A.length≤m →
      ∀ n≥N, D*(gain m*n)+n ≤ D*(width m*outside A s n) := by
  obtain ⟨D,N,hD,h⟩ := strict_inside hc hm hu
  refine ⟨D,N,hD,?_⟩
  intro s A ha n hn
  have ht := h s A ha n hn
  have hg := gain_lt hm hu
  have he : width m*n=(width m-gain m)*n+gain m*n := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt hg)]
  have hf := congrArg (fun x => D*(width m*x)) (Phase.complement A s n)
  rw [Nat.mul_add,Nat.mul_add,he,Nat.mul_add] at hf
  omega

end LangtonsAnt.RangePower.Root.TraceBook
