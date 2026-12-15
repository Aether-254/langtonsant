import RateRank

/-!
# A vertical skyline measured at the actual witness

The cost is evaluated at the height of the witness rather than the
moving level. Raising the level can only remove witnesses.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Profile (top top_le top_ge top_member)
noncomputable section

def skyline (s : State) (n : Nat) (A : List Point) (K k M : Nat) (y x : Int) :=
  top (fun i => ∃ z : Int, y≤z ∧ (x,z)∈A ∧ cost A K k z i < visits s n (x,z)) M

variable {s : State} {A : List Point} {K k M n i : Nat} {x y z : Int}

theorem sky_le (s : State) (n : Nat) (A : List Point) (K k M : Nat) (y x : Int) :
    skyline s n A K k M y x ≤ M := top_le _ _

theorem start (hi : i≤M) (hz : y≤z) (hp : (x,z)∈A)
    (hv : cost A K k z i < visits s n (x,z)) : i ≤ skyline s n A K k M y x :=
  top_ge hi ⟨z,hz,hp,hv⟩

theorem source (h : 0<i) (hi : i ≤ skyline s n A K k M y x) :
    ∃ z : Int, y≤z ∧ (x,z)∈A ∧ cost A K k z i < visits s n (x,z) := by
  obtain ⟨z,hz,hp,hv⟩ := top_member (Nat.lt_of_lt_of_le h hi)
  exact ⟨z,hz,hp,Nat.lt_of_le_of_lt (cost_level _ _ _ _ hi) hv⟩

theorem down (s : State) (n : Nat) (A : List Point) (K k M : Nat) (y x : Int) :
    skyline s n A K k M (y+1) x ≤ skyline s n A K k M y x := by
  by_cases h : 0<skyline s n A K k M (y+1) x
  · obtain ⟨z,hz,hp,hv⟩ := source h (Nat.le_refl _)
    exact start (sky_le _ _ _ _ _ _ _ _) (by omega) hp hv
  · omega

theorem erased (h : skyline s n A K k M (y+1) x < skyline s n A K k M y x) :
    (x,y)∈A ∧ cost A K k y (skyline s n A K k M y x) < visits s n (x,y) := by
  obtain ⟨z,hz,hp,hv⟩ := source (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.le_refl _)
  by_cases he : y+1≤z
  · exact False.elim (Nat.not_lt_of_ge (start (sky_le _ _ _ _ _ _ _ _) he hp hv) h)
  rw [show z=y by omega] at hp hv
  exact ⟨hp,hv⟩

theorem sky_flip (s : State) (n : Nat) (A : List Point) (K k M : Nat) (y x : Int) :
    skyline (mirror s) n (A.map reflect) K k M y (-x) = skyline s n A K k M y x := by
  unfold skyline
  congr 1
  funext i
  apply propext
  constructor
  · rintro ⟨z,hz,hp,hv⟩
    obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp hp
    simp [reflect] at he
    rw [he.1,he.2] at hm
    rw [cost_flip] at hv
    change cost A K k z i < visits (mirror s) n (reflect (x,z)) at hv
    rw [mirror_visits] at hv
    exact ⟨z,hz,hm,hv⟩
  · rintro ⟨z,hz,hp,hv⟩
    refine ⟨z,hz,List.mem_map.mpr ⟨_,hp,rfl⟩,?_⟩
    rw [cost_flip]
    rwa [←mirror_visits] at hv

end
end LangtonsAnt.RangePower.Surge.Rate
