import TimeSites

/-!
# Propagating time counts across neighboring residue columns

Sum the vertical current up to an unqueried endpoint. One such endpoint
exists within the number of distinct queried cells. The cost involves
the total mass of the neighboring column rather than a maximum per site.
-/

namespace LangtonsAnt.Picket.Time
open Mouth (column tally tally_mono visits_eq)
open Mouth.Pocket (current integrated current_le incidence)

noncomputable section

variable {s : State} {n m : Nat} {xs : List Point} {F : Point → Prop} {x : Int}

private theorem edge (hc : Covers s n xs) (hf : ∀ p, p.1=x-1 → F p) (y : Int) :
    current s x y n ≤ 2*tally F s n + 7*xs.length := by
  obtain ⟨i,hi,hz⟩ := avoid hc x y
  have h₀ := current_le s x (y+i) n
  rw [visits_eq,hz] at h₀
  have h₁ := integrated s x y n i
  have h₂ : tally (column (x-1) y i) s n ≤ tally F s n :=
    tally_mono (fun p h => hf p h.1) _ _
  omega

theorem west (hc : Covers s n xs) (hf : ∀ p, p.1=x-1 → F p) (y : Int) :
    tally (fun q => q=(x,y)) s n ≤ 4*tally F s n + 14*xs.length + 2 := by
  have := edge hc hf y
  have := edge hc hf (y+1)
  have hh := incidence s x y n
  rw [visits_eq] at hh
  omega

theorem east (hc : Covers s n xs) (hf : ∀ p, p.1=x+1 → F p) (y : Int) :
    tally (fun q => q=(x,y)) s n ≤ 4*tally F s n + 14*xs.length + 2 := by
  let G := fun q => F (rotatePoint .south q)
  have hh := west (hc.rotate .south) (x:=-x) (F:=G) (by
    intro p hp
    exact hf _ (by simp only [rotatePoint];omega)) (-y)
  rw [tally_rotation,tally_rotation,List.length_map] at hh
  have h₀ : (fun p => G (rotatePoint .south p))=F := by
    funext p
    simp [G,rotatePoint]
  have h₁ : (fun p => rotatePoint .south p=(-x,-y))=(fun p => p=(x,y)) := by
    funext p
    simp [rotatePoint,Prod.ext_iff]
  rw [h₀,h₁] at hh
  exact hh

def Ring (j : Int) (m : Nat) (p : Point) : Prop :=
  (p.1-j)%11≤(m:Int) ∨ 11-(m:Int)≤(p.1-j)%11

theorem band_step (hc : Covers s n xs) (j : Int) (m : Nat) :
    tally (Ring j (m+1)) s n ≤
      xs.length*(4*tally (Ring j m) s n+14*xs.length+2) := by
  apply bound_points hc
  rintro ⟨x,y⟩ h
  by_cases h₀ : Ring j m (x,y)
  · have := tally_mono (f:=fun q => q=(x,y)) (g:=Ring j m)
      (fun _ he => he ▸ h₀) s n
    omega
  by_cases h₁ : Ring j m (x-1,y)
  · apply west hc
    intro p hp
    simp only [Ring] at h₁ ⊢
    omega
  apply east hc
  intro p hp
  simp only [Ring] at h h₀ h₁ ⊢
  omega

theorem band (hc : Covers s n xs) (j : Int) (m : Nat) :
    tally (Ring j m) s n + (4*xs.length+1) ≤
      (4*xs.length+1)^m*(mass Prod.fst j s n+(4*xs.length+1)) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    apply Nat.add_le_add_right
    apply tally_mono
    intro p hp
    unfold Ring at hp
    omega
  | succ m ih =>
    have hh := band_step hc j m
    have hmul := Nat.mul_le_mul_left xs.length
      (show 4*tally (Ring j m) s n+14*xs.length+2≤4*(tally (Ring j m) s n+(4*xs.length+1))
        by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ (4*xs.length+1),Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4 xs.length]
    rw [Nat.mul_left_comm xs.length 4] at hmul
    omega

end
end LangtonsAnt.Picket.Time
