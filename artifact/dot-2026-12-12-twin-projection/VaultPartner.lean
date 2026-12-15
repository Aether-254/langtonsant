import VaultHalf

/-!
# A charge bound for any lift with a flat incident edge at every phase

The lift may increase by one over a full turn. At an internal edge
crossing phase zero the seam correction in `Window.lifted` cancels
this increase exactly. In particular, there is no extra representative
needed at the wrap, even when the retained window is disconnected.
-/
namespace LangtonsAnt.RankPorts.Vault

namespace Window
variable (w : Window) {f : Nat → Int}

theorem flat_lifted (hcycle : f w.period=f 0+1) {i : Nat}
    (hi : i ∈ w.live) (hj : w.next i ∈ w.live) (he : f (i+1)=f i) :
    w.lifted f (w.next i)=w.lifted f i := by
  have hp := (w.mem.mp hi).1
  have hk : w.next i ≠ w.cut := by
    intro h
    have hx := (w.mem.mp hj).2
    rw [h,w.seam] at hx
    contradiction
  unfold lifted
  by_cases h : i+1<w.period
  · have hn : w.next i=i+1 := Nat.mod_eq_of_lt h
    rw [hn] at hk ⊢
    split <;> split <;> omega
  · have hn : w.next i=0 := by
      rw [next,show i+1=w.period by omega,Nat.mod_self]
    rw [hn] at hk ⊢
    rw [show i+1=w.period by omega] at he
    have := w.cut_lt
    split <;> split <;> omega

theorem small_by_height {H : Nat} (ht : w.Fits H) (hh : H ≤ 148)
    (f g : Nat → Int) {i : Nat} (hr : w.height f i ≤ 76)
    (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.clock H f g i ∧ w.clock H f g i ≤ 6000 := by
  have h₁ := Int.mul_le_mul_of_nonneg_left
    (show (w.height f i : Int)-38 ≤ 38 by omega) (show (0 : Int) ≤ H by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (show (-38 : Int) ≤ (w.height f i : Int)-38 by omega) (show (0 : Int) ≤ H by omega)
  have := w.stamp_le ht i
  unfold clock
  omega

end Window

namespace Wall
variable (w : Wall) {f : Nat → Int}

def Partner (f : Nat → Int) :=
  ∀ i, i < w.period → ∃ a, a<w.period ∧ (i=a ∨ i=w.window.next a) ∧ f (a+1)=f a

theorem pair_height {a : Nat} (ha : a<w.period) :
    w.height (w.window.next a)=w.height a+1 ∨
    w.height (w.window.next a)=w.height a-1 := by
  have h := w.step a ha
  change w.height ((a+1)%w.period)=_ ∨ w.height ((a+1)%w.period)=_
  by_cases hi : a+1<w.period
  · rw [Nat.mod_eq_of_lt hi]
    exact h
  · rw [show a+1=w.period by omega,w.cycle] at h
    rw [show a+1=w.period by omega,Nat.mod_self]
    exact h

theorem covered (hf : w.Partner f) (hcycle : f w.period=f 0+1) :
    w.window.live.map (w.window.lifted f) ⊆ w.cover.map (w.window.lifted f) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  by_cases hm : i ∈ w.cover
  · exact List.mem_map_of_mem hm
  have hpar : ((w.depth:Int)-w.height i)%2≠1 := fun h =>
    hm (w.mem_cover.mpr ⟨hi,h⟩)
  obtain ⟨hip,hih⟩ := w.mem.mp hi
  obtain ⟨a,ha,hj,he⟩ := hf i hip
  have ht := w.pair_height ha
  have hn : w.window.next a<w.period := Nat.mod_lt _ (Nat.zero_lt_of_lt ha)
  rcases hj with rfl|rfl
  · have hk : w.window.next i ∈ w.window.live := w.mem.mpr ⟨hn,by omega⟩
    exact List.mem_map.mpr ⟨_,w.mem_cover.mpr ⟨hk,by omega⟩,
      w.window.flat_lifted hcycle hi hk he⟩
  · have hk : a ∈ w.window.live := w.mem.mpr ⟨ha,by omega⟩
    exact List.mem_map.mpr ⟨_,w.mem_cover.mpr ⟨hk,by omega⟩,
      (w.window.flat_lifted hcycle hk hi he).symm⟩

theorem height_le_charge (hf : w.Partner f) (hcycle : f w.period=f 0+1) (i : Nat) :
    w.window.height f i ≤ w.charge w.depth := by
  have ht := squeeze_cover (w.covered hf hcycle) (w.window.lifted f i)
  rw [List.length_map,w.length_cover] at ht
  exact ht

theorem small_of_fit (hf : w.Partner f) (hcycle : f w.period=f 0+1)
    (hd : 0<w.depth) {H : Nat} (ht : w.window.Fits H) (hh : H≤148)
    (g : Nat → Int) {i : Nat} (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.window.clock H f g i ∧ w.window.clock H f g i ≤ 6000 := by
  apply w.window.small_by_height ht hh f g _ hg
  have := w.height_le_charge hf hcycle i
  rw [w.fits_iff hd] at ht
  omega

end Wall
end LangtonsAnt.RankPorts.Vault
