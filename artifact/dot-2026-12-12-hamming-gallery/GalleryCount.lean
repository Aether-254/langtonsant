import LatchPower

/-!
# Hamming occupation relative to a finite library of boards

The library stays fixed within the window but may depend on the
entire window. The index of the approximating board may change at
every tick. Repeated entries are harmless. No finite support or
decidable equality on boards is needed.
-/
namespace LangtonsAnt.Hamming.Gallery
open Latch

def Close (cs : List Board) (k : Nat) (u : State) : Prop :=
  ∃ c ∈ cs, Ball c k u

theorem direct (A : Base) (cs : List Board) (s : State) (T n : Nat) :
    count (Close cs A.radius) (run s T) n ≤ cs.length * A.cap :=
  count_union cs (fun c => Ball c A.radius) (fun c _ => A.bound c (run s T) n)

theorem estimate (A : Base) (cs : List Board) (k : Nat) (s : State) (T n D : Nat)
    (hD : 0 < D) :
    D * count (Close cs k) (run s T) n ≤
      n + (coeff A k * cs.length * D)^degree A.radius k := by
  by_cases h : 0 < cs.length
  · have hv := Scales.count_union_scaled cs (fun c => Ball c k)
      (fun c _ => ball_bound A k (cs.length*D) (Nat.mul_pos h hD) c (run s T) n)
    rw [Nat.mul_assoc,← Nat.mul_assoc (coeff A k)] at hv
    exact Nat.le_of_mul_le_mul_left hv h
  · rw [count_none (by rintro _ _ ⟨c,hc,_⟩;have := List.length_pos_of_mem hc;omega),
      Nat.mul_zero]
    exact Nat.zero_le _

theorem power (A : Base) (cs : List Board) (k : Nat) (s : State) (T n : Nat) :
    (count (Close cs k) (run s T) n)^degree A.radius k ≤
      (3*(coeff A k * cs.length))^degree A.radius k * n^(degree A.radius k-1) :=
  Scales.power_of_bound (degree_pos _ _) (count_le _ _ _) (estimate A cs k s T n)

theorem sparse (A : Base) (cs : List Board) (k : Nat) (s : State) (T n D : Nat)
    (h : (coeff A k * cs.length * (2*D))^degree A.radius k ≤ n) :
    D * count (Close cs k) (run s T) n ≤ n := by
  by_cases hD : D=0
  · simp [hD]
  have hm := estimate A cs k s T n (2*D) (by omega)
  rw [Nat.mul_assoc] at hm
  omega

theorem length_le {P : State → Prop} {s : State} {T n : Nat}
    (h : ∀ i < n, P (run s (T+i))) : n ≤ count P (run s T) n := by
  have hs : List.range n ⊆ slots P (run s T) n := by
    intro i hi
    have hh := List.mem_range.mp hi
    exact mem_slots.mpr ⟨hh,by rw [← run_add];exact h i hh⟩
  have hh := List.nodup_range.length_le_of_subset hs
  rw [List.length_range] at hh
  exact hh

theorem covering (A : Base) (cs : List Board) (k : Nat) (s : State) (T n : Nat)
    (h : ∀ i < n, Close cs k (run s (T+i))) :
    n ≤ (coeff A k * cs.length * 2)^degree A.radius k := by
  have := estimate A cs k s T n 2 (by decide)
  have := length_le h
  omega

theorem covering_seven (cs : List Board) (s : State) (T n : Nat)
    (h : ∀ i < n, Close cs 7 (run s (T+i))) :
    n ≤ cs.length * 7189549636383720 :=
  Nat.le_trans (length_le h) (direct seed cs s T n)

end LangtonsAnt.Hamming.Gallery
