import ShoalClear
import ShoalTilt

/-!
# The top slope 28/5 and an explicit finite test below slope six
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
variable {A B C : Int} {P : Nat} {r : Nat → Bool}

variable (hthree : ¬Hit 3) (tab : Sunset.Checked) (cyan : Cyan.Checked 34)
include hthree tab cyan

theorem threshold (ha : 0≤A) (hb : 0<B) (hs : A<6*B) :
    Bound A B C ↔ C≤base A B ∧
      ∀ n : Nat, 5≤n → (n:Int)<2*B → (6*B-A)*(n:Int)<2*B → Hit n → C≤contact A B n := by
  rw [reduction tab ha (by omega) (by omega)]
  constructor
  · exact fun ⟨h,g⟩ => ⟨h,fun n _ _ _ => g n⟩
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro n hh
    by_cases he : (6*B-A)*(n:Int)<2*B
    · exact g n (starts_five hthree cyan hh) (finite hs he) he hh
    · exact Int.le_trans h (base_contact.mpr (by omega))

theorem edge (ha : 0≤A) (hb : 0<B) (hs : 5*A≤28*B)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (he : A*layerWidth P r+base A B=B*(P:Int)) :
    P=104 ∨ (5*A=28*B ∧ P=160 ∧ layerWidth P r=20) := by
  obtain ⟨hg,hp⟩ := tab.frontier h hd
  have hs₀ : Bound 28 5 240 :=
    (up_to_fifth hthree tab cyan (by decide) (by decide)).mpr (by decide)
  have hw := hs₀ h hd
  by_cases hh : P=104
  · exact .inl hh
  · have := balance ha hb hs (by omega : 104<(P:Int)) hw he
    have := TwoCellDiagonal.period_mod_four_eq_zero h hd
    omega

theorem test_five : Bound 17 3 142 ↔ ¬Hit 5 := by
  rw [show (142:Int)=base 17 3 by decide,after_four hthree tab cyan (by decide) (by decide) (by decide)]
  constructor
  · exact fun h => h 5 (by decide) (by decide) (by decide)
  · intro h n hn hh _ hc
    exact h ((show n=5 by omega) ▸ hc)

end LangtonsAnt.RankPorts.TwinWall.Shoal
