import QuietTubes

/-!
# Extending a plateau by four-snapshot layers

If f starts at zero and changes by at most one in any four
consecutive transitions, a plateau of height k and length L
forces extra area at both ends. The statement uses no ant
dynamics. All areas sum over half-open snapshot intervals.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea
open Tubes (area append)

def Slow (f : Nat → Nat) :=
  f 0=0 ∧ ∀ u v, u≤v+4 → v≤u+4 → f u≤f v+1

def Plateau (f : Nat → Nat) (t L k : Nat) :=
  ∀ m, t<m → m≤t+L → k≤f m

variable {f : Nat → Nat} {t L k j : Nat}

theorem widen (hs : Slow f) (hl : 0<L) (hk : 2≤k)
    (hp : Plateau f t L k) : 4≤t ∧ Plateau f (t-4) (L+8) (k-1) := by
  have ht : 4≤t := by
    apply Classical.byContradiction
    intro hn
    have := hs.1
    have := hs.2 (t+1) 0 (by omega) (by omega)
    have := hp (t+1) (by omega) (by omega)
    omega
  refine ⟨ht,?_⟩
  intro m hm hu
  let i := max (t+1) (min m (t+L))
  have := hp i (by unfold i;omega) (by unfold i;omega)
  have := hs.2 i m (by unfold i;omega) (by unfold i;omega)
  omega

theorem gain (hs : Slow f) (hl : 0<L) (hk : 2≤k)
    (hp : Plateau f t L k) :
    area f (t+1) (t+L+1)+8*(k-1) ≤ area f (t-4+1) (t+L+5) := by
  obtain ⟨ht,hh⟩ := widen hs hl hk hp
  have h₁ := Tubes.lower (a:=t-4+1) (z:=t+1) (k:=k-1) (f:=f)
    (fun m hm hu => hh m hm (by omega))
  have h₂ := Tubes.lower (a:=t+L+1) (z:=t+L+5) (k:=k-1) (f:=f)
    (fun m hm hu => hh m (by omega) (by omega))
  rw [show t+1-(t-4+1)=4 by omega] at h₁
  rw [show t+L+5-(t+L+1)=4 by omega] at h₂
  rw [append _ (by omega : t-4+1≤t+1) (by omega),
    append _ (z:=t+L+5) (by omega : t+1≤t+L+1) (by omega)]
  omega

theorem layers (hs : Slow f) (hl : 0<L) (hp : Plateau f t L k) (hj : j<k) :
    4*j≤t ∧ Plateau f (t-4*j) (L+8*j) (k-j) ∧
    k*L+8*j*k≤area f (t-4*j+1) (t+L+4*j+1)+4*j*(j+1) := by
  induction j with
  | zero =>
    have hh := Tubes.lower (a:=t+1) (z:=t+L+1) (k:=k) (f:=f)
      (fun m hm hu => hp m hm (by omega))
    rw [show t+L+1-(t+1)=L by omega] at hh
    simpa using And.intro hp hh
  | succ j ih =>
    obtain ⟨ht,he,ha⟩ := ih (by omega)
    obtain ⟨hu,hq⟩ := widen hs (by omega) (by omega) he
    have hv := gain hs (by omega) (by omega) he
    rw [show t-4*j+(L+8*j)+1=t+L+4*j+1 by omega,
      show t-4*j+(L+8*j)+5=t+L+4*(j+1)+1 by omega,
      show t-4*j-4=t-4*(j+1) by omega] at hv
    rw [show t-4*j-4=t-4*(j+1) by omega,show L+8*j+8=L+8*(j+1) by omega,
      show k-j-1=k-(j+1) by omega] at hq
    refine ⟨by omega,hq,?_⟩
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at ha hv ⊢
    omega

theorem full (hs : Slow f) (hl : 0<L) (hp : Plateau f t L k) :
    4*(k-1)≤t ∧ k*(L+4*(k-1))≤area f (t-4*(k-1)+1) (t+L+4*(k-1)+1) := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨ht,_,ha⟩ := layers hs hl hp (Nat.lt_succ_self k)
    refine ⟨ht,?_⟩
    rw [Nat.add_sub_cancel]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at ha ⊢
    rw [Nat.mul_comm k (4*k)]
    simp only [Nat.mul_assoc] at ha ⊢
    omega

end LangtonsAnt.BlackCountBound.Sluice.HueArea
