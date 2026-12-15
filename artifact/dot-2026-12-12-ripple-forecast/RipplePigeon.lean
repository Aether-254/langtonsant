import RippleAlmanac

/-!
# Pricing rank-zero representatives by a two-dimensional slot bound

A set of representatives of the full drift is injected into a finite
rectangle. Its rows are of one parity in a specified integer strip.
The lane coordinate and even the rank coordinate are parameters.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {m W r : Nat} {L : Int} {xs : List Nat}

theorem pack (f g : Nat → Nat) (N : Nat) (hn : xs.Nodup)
    (hf : ∀ i∈xs, f i<N) (hg : ∀ i∈xs, g i<m)
    (hc : ∀ i∈xs, ∀ j∈xs, f i=f j → g i=g j → i=j) : xs.length≤m*N := by
  let z := fun i => m*f i+g i
  have hd : (xs.map z).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hn
    intro i j hi hj ne he
    have he₁ := congrArg (fun a => a%m) he
    change (m*f i+g i)%m=(m*f j+g j)%m at he₁
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (hg i hi),
      Nat.mod_eq_of_lt (hg j hj)] at he₁
    have he₂ := congrArg (fun a => a/m) he
    have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le _) (hg i hi)
    change (m*f i+g i)/m=(m*f j+g j)/m at he₂
    rw [Nat.mul_add_div hm,Nat.mul_add_div hm,he₁] at he₂
    exact ne (hc i hi j hj (Nat.add_right_cancel he₂) he₁)
  have hs : xs.map z ⊆ List.range (m*N) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have h₁ := Nat.mul_le_mul_left m (hf i hi)
    rw [Nat.mul_succ] at h₁
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hg i hi) _) h₁)
  simpa using hd.length_le_of_subset hs

def rows (W r : Nat) := (W+2-r)/2

theorem strip_bound (height lane : Point → Int) (v : Point) (pos : Nat → Point)
    (hc : ∀ p q, height p=height q → lane p=lane q → Drift.SameClass v p q)
    (hn : xs.Nodup) (hs : ∀ i∈xs, ∀ j∈xs, i≠j → ¬Drift.SameClass v (pos i) (pos j))
    (hl : ∀ i∈xs, 0≤lane (pos i) ∧ lane (pos i)<m)
    (hh : ∀ i∈xs, L≤height (pos i) ∧ height (pos i)≤L+W)
    (hr : ∀ i∈xs, (height (pos i)-L)%2=r) :
    xs.length≤m*rows W r := by
  let f := fun i => (height (pos i)-L).toNat/2
  let g := fun i => (lane (pos i)).toNat
  apply pack f g _ hn
  · intro i hi
    have := hh i hi
    have := hr i hi
    unfold f rows
    omega
  · intro i hi
    have := hl i hi
    unfold g
    omega
  · intro i hi j hj hf hg
    apply Classical.byContradiction
    intro ne
    apply hs i hi j hj ne
    apply hc
    · have := hh i hi
      have := hh j hj
      have := hr i hi
      have := hr j hj
      unfold f at hf
      omega
    · have := hl i hi
      have := hl j hj
      unfold g at hg
      omega

end LangtonsAnt.Ripple.Fibre
