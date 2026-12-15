import ShoalCaps

/-!
# Reduction after removing the (136,16) obstruction

The contact reductions in the preceding modules remain independent
of this exact-period calculation.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal

variable (hthree : ¬Hit 3)
include hthree

theorem starts_five {n : Nat} (cyan : Cyan.Checked 34) (hh : Hit n) : 5≤n := by
  have hl := hh.lower
  have h₁ : n≠3 := fun he => hthree (he ▸ hh)
  have h₂ : n≠4 := fun he => fourth_clear cyan (he ▸ hh)
  omega

variable {A B C : Int} (tab : Sunset.Checked) (cyan : Cyan.Checked 34)
include tab cyan

theorem up_to_fifth (ha : 0≤A) (hs : 5*A≤28*B) :
    Bound A B C ↔ C≤base A B := by
  rw [fifth tab cyan ha hs]
  exact ⟨And.left,fun hc => ⟨hc,fun hh => (hthree hh).elim⟩⟩

theorem physical_up_to_fifth (ha : 0≤A) (hs : 5*A≤28*B) :
    Difference A B C ↔ C≤base A B := by
  rw [difference_iff ha,up_to_fifth hthree tab cyan ha hs]

theorem after_four (ha : 0≤A) (hb : 0<B) (hs : A<6*B) :
    Bound A B (base A B) ↔
      ∀ n : Nat, 5≤n → (n:Int)<2*B → (6*B-A)*(n:Int)<2*B → ¬Hit n := by
  rw [finite_support_test tab ha hb hs]
  exact ⟨fun h n hn => h n (by omega),fun h n _ hi hc hh =>
    h n (starts_five hthree cyan hh) hi hc hh⟩

end LangtonsAnt.RankPorts.TwinWall.Shoal
