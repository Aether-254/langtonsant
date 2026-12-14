import VaultTime

/-!
# A period-free, lane-independent port clock

Keep any subset of phases avoiding a single chosen seam. Only transfers
whose *two endpoints* are kept are asserted, and only along the original
cycle. No new trajectory or periodic word is claimed. The chosen lift
and the bounded gauge are independent of the number of lanes.
-/
namespace LangtonsAnt.RankPorts.Vault

structure Window where
  period : Nat
  cut : Nat
  cut_lt : cut < period
  keep : Nat → Bool
  seam : keep cut = false

namespace Window
variable (w : Window)

def live : List Nat := (List.range w.period).filter w.keep

def next (i : Nat) := (i+1)%w.period

def price (i : Nat) := if w.keep (w.next i) then 1 else 4

def exits := w.live.countP (fun i => !w.keep (w.next i))

def raw (i : Nat) := i + if i < w.cut then w.period else 0

def lifted (f : Nat → Int) (i : Nat) := f i + if i < w.cut then 1 else 0

def stamp (i : Nat) := tick w.raw w.price w.live (w.raw i)

def height (f : Nat → Int) (i : Nat) :=
  squeeze (w.live.map (w.lifted f)) (w.lifted f i)

def clock (H : Nat) (f g : Nat → Int) (i : Nat) : Int :=
  w.stamp i - (H : Int)*((w.height f i : Int)-38) + g i

def Fits (H : Nat) : Prop := w.live.length + 3*w.exits + 4 ≤ H

def wrap (i : Nat) : Int := if i+1 = w.period then 1 else 0

theorem mem {i : Nat} : i ∈ w.live ↔ i < w.period ∧ w.keep i = true := by
  simp only [live,List.mem_filter,List.mem_range]

theorem cost : bill w.price w.live = w.live.length + 3*w.exits := by
  unfold exits
  generalize w.live = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,List.countP_cons] at ih ⊢
    cases ha : w.keep (w.next a) <;> simp only [price,ha,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte] <;> omega

private theorem raw_bound {i : Nat} (hi : i < w.period) :
    w.cut ≤ w.raw i ∧ w.raw i < w.cut+w.period := by
  have := w.cut_lt
  unfold raw;split <;> omega

private theorem raw_inj : ∀ i ∈ w.live, ∀ j ∈ w.live, w.raw i = w.raw j → i = j := by
  intro i hi j hj he
  have := (w.mem.mp hi).1
  have := (w.mem.mp hj).1
  unfold raw at he;split at he <;> split at he <;> omega

private theorem raw_next {i : Nat} (hi : i ∈ w.live) (hj : w.next i ∈ w.live) :
    w.raw (w.next i) = w.raw i+1 ∧
    (if w.next i < w.cut then (1 : Int) else 0) =
      (if i < w.cut then 1 else 0) + w.wrap i := by
  have hc := w.cut_lt
  have hi := (w.mem.mp hi).1
  have hj := (w.mem.mp hj).2
  have hk : w.next i ≠ w.cut := by intro h;rw [h,w.seam] at hj;contradiction
  unfold raw wrap
  by_cases h : i+1 < w.period
  · have he : w.next i = i+1 := Nat.mod_eq_of_lt h
    rw [he] at hk ⊢
    split <;> split <;> split <;> omega
  · have he : w.next i = 0 := by
      rw [next, show i+1 = w.period by omega,Nat.mod_self]
    rw [he] at hk ⊢
    split <;> split <;> split <;> omega

private theorem live_next (i : Nat) (hi : i ∈ w.live) :
    4 ≤ w.price i ∨ (w.price i = 1 ∧ ∃ j ∈ w.live, w.raw j = w.raw i+1) := by
  unfold price
  split
  next h =>
    have hpos := w.cut_lt
    have hj : w.next i ∈ w.live := w.mem.mpr ⟨Nat.mod_lt _ (by omega),h⟩
    exact .inr ⟨rfl,_,hj,(w.raw_next hi hj).1⟩
  next => exact .inl (Nat.le_refl _)

theorem stamp_le {H : Nat} (ht : w.Fits H) (i : Nat) : w.stamp i+4 ≤ H := by
  have h : w.stamp i ≤ bill w.price w.live := tick_le _ _ _ _
  rw [w.cost] at h
  unfold Fits at ht
  omega

/-- A single active edge transports exactly the required lag. -/
theorem step (H : Nat) (f g : Nat → Int) {i : Nat}
    (hi : i ∈ w.live) (hj : w.next i ∈ w.live)
    {d : Int} (he : f (w.next i) + w.wrap i = f i+d) (hd : -1 ≤ d ∧ d ≤ 1) :
    w.clock H f g (w.next i) = w.clock H f g i +
      (1 - H*d + (g (w.next i) - g i)) := by
  obtain ⟨ha,hb⟩ := w.raw_next hi hj
  have hp : w.price i = 1 := ite_eq_left (w.mem.mp hj).2
  have hs : w.stamp (w.next i) = w.stamp i+1 := by
    unfold stamp
    rw [ha,tick_step w.price (l:=w.live) (List.nodup_range.filter _) w.raw_inj hi,hp]
  have he' : w.lifted f (w.next i) = w.lifted f i+d := by unfold lifted;omega
  have hr : (w.height f (w.next i) : Int) = w.height f i+d :=
    squeeze_step (List.mem_map_of_mem hi) (List.mem_map_of_mem hj) he' hd
  unfold clock
  rw [hs,hr,Int.mul_sub,Int.mul_add,Int.mul_sub]
  omega

private theorem unwrap (f : Nat → Int) (i : Nat) :
    (w.raw i : Int) - w.period*w.lifted f i = i - (w.period : Int)*f i := by
  unfold raw lifted
  split <;> simp [Int.mul_add] <;> omega

/-- Stable gaps are taken in the original clock. Four ticks are
retained even if the original cycle is arbitrarily long. -/
theorem gap {H : Nat} (ht : w.Fits H) (f g : Nat → Int) {i j : Nat}
    (hi : i ∈ w.live) (hj : j ∈ w.live) (hg : g i = g j)
    (hs : (i : Int) - w.period*f i + 4 ≤ j - (w.period : Int)*f j) :
    w.clock H f g i + 4 ≤ w.clock H f g j := by
  rw [← w.unwrap,← w.unwrap] at hs
  unfold clock
  rw [hg]
  by_cases h : w.lifted f j < w.lifted f i
  · have hr : w.height f j < w.height f i :=
      squeeze_strict (List.mem_map_of_mem hj) h
    have he := Int.mul_le_mul_of_nonneg_left
      (show (w.height f j : Int)-38+1 ≤ w.height f i-38 by omega)
      (show (0 : Int) ≤ H by omega)
    rw [Int.mul_add,Int.mul_one] at he
    have := w.stamp_le ht i
    omega
  by_cases e : w.lifted f i = w.lifted f j
  · rw [e] at hs
    have hr : w.height f i = w.height f j := by unfold height;rw [e]
    have hh : w.stamp i+4 ≤ w.stamp j :=
      tick_gap (l:=w.live) (List.nodup_range.filter _) w.raw_inj w.live_next hi (by decide)
        (show w.raw i+4 ≤ w.raw j by omega)
    rw [hr]
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left
      (show w.lifted f i + 1 ≤ w.lifted f j by omega) (show 0 ≤ (w.period : Int) by omega)
    rw [Int.mul_add,Int.mul_one] at hm
    have := w.raw_bound (w.mem.mp hi).1
    have := w.raw_bound (w.mem.mp hj).1
    omega

/-- Range required by the 17-bit packed matrix checker. -/
theorem small {H : Nat} (ht : w.Fits H) (hh : H ≤ 148) (hl : w.live.length ≤ 76)
    (f g : Nat → Int) {i : Nat} (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.clock H f g i ∧ w.clock H f g i ≤ 6000 := by
  have hr : w.height f i ≤ 76 := by
    have hx := squeeze_le (w.live.map (w.lifted f)) (w.lifted f i)
    rw [List.length_map] at hx
    exact Nat.le_trans hx hl
  have h₁ := Int.mul_le_mul_of_nonneg_left
    (show (w.height f i : Int)-38 ≤ 38 by omega) (show (0 : Int) ≤ H by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (show (-38 : Int) ≤ (w.height f i : Int)-38 by omega) (show (0 : Int) ≤ H by omega)
  have := w.stamp_le ht i
  unfold clock
  omega

end Window
end LangtonsAnt.RankPorts.Vault
