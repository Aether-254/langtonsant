import QuietFiveExact

/-!
# Error on the entire five-transition bracket

The pair envelope is exact at the endpoints. Its four strict
interior snapshots all have the same shortfall, either zero
or one. The inclusive bracket therefore needs a correction
of zero or four.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RankUnion (envelope bill mass)
open XorArea (support)
open Tubes (area)

variable {s : State} {a i : Nat}

theorem hidden (s : State) (a : Nat) :
    Missing s a ↔
      mass s (tone s a) (a+1)=mass s (tone s a) a+1 ∧
      mass s (tone s a) (a+1)=mass s (tone s a) (a+5)+1 := by
  have hh := edge (s:=s) (a:=a) (C:=tone s a) rfl
  unfold Missing
  split at hh
  · rename_i hp
    simp [hp]
    omega
  rename_i hp
  simp [hp]
  omega

theorem erased_first (hp : (run s a).pos∈support s a) :
    fee s a=0 ∧ ∀ j, a<j → j<a+5 →
      envelope s (samples s a) j=(support s j).length := by
  have he : fee s a=0 := by simp [fee,hp]
  refine ⟨he,?_⟩
  intro j ha hz
  rw [interior_sum s ha hz,he,Nat.add_zero]

theorem six (f : Nat → Nat) (a : Nat) :
    area f a (a+6)=f a+f (a+1)+f (a+2)+f (a+3)+f (a+4)+f (a+5) := by
  rw [area,show a+6-a=6 by omega,show List.range 6=[0,1,2,3,4,5] by decide]
  simp [Nat.add_assoc]

theorem total (s : State) (a : Nat) :
    area (fun i => (support s i).length) a (a+6)=bill s (samples s a) a (a+6)+4*fee s a := by
  have hl : envelope s (samples s a) a=(support s a).length :=
    RankUnion.reconstruct s (by simp : a∈[a,a+5]) (by simp : a∈[a,a+5])
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hr : envelope s (samples s a) (a+5)=(support s (a+5)).length :=
    RankUnion.reconstruct s (by simp : a+5∈[a,a+5]) (by simp : a+5∈[a,a+5])
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have h₁ := interior_sum s (by omega : a<a+1) (by omega)
  have h₂ := interior_sum s (by omega : a<a+2) (by omega)
  have h₃ := interior_sum s (by omega : a<a+3) (by omega)
  have h₄ := interior_sum s (by omega : a<a+4) (by omega)
  rw [←RankUnion.integrate,six,six]
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankFive
