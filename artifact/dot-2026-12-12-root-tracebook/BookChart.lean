import AdaptiveCheck

/-!
# A two-parameter clock for short traces

Row m is the number of distinct sites allowed. Column M is an
upper bound on the number of initially black sites. The last
column also bounds completely unrestricted boards. The table
itself will be checked against both an adaptive scan and explicit
finite boards.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

/-- Little-endian six-bit entries; rows 0,…,18 and columns 0,…,7. -/
def packed : Nat :=
  0xdf4c71b6c9a5beebaaaa6964badb69a65923a699a68a185ba2896586081a86185f79c69982081d75b5d66db6db69759569a69a6565544d34d34d248c49249249144b34d34d34d2ca30c30c30c2071c71c71c71c61861861861850c30c30c30c3082082082082041041041041000000000000

def chart (m M : Nat) := (packed >>> (6*(8*m+min M 7))) % 64

def cap (m : Nat) := chart m 7
def ink (m : Nat) := min 7 (m/2-1)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem chart_table : (List.range 19).map (fun m => (List.range 8).map (chart m)) =
    [[0,0,0,0,0,0,0,0],
     [1,1,1,1,1,1,1,1],
     [2,2,2,2,2,2,2,2],
     [3,3,3,3,3,3,3,3],
     [5,6,6,6,6,6,6,6],
     [6,7,7,7,7,7,7,7],
     [7,8,12,12,12,12,12,12],
     [10,11,13,13,13,13,13,13],
     [11,17,17,18,18,18,18,18],
     [12,18,18,19,19,19,19,19],
     [20,21,22,25,26,26,26,26],
     [21,22,23,26,27,27,27,27],
     [22,23,27,29,29,32,32,32],
     [25,26,28,30,31,33,33,33],
     [26,32,32,33,37,37,40,40],
     [27,33,33,34,38,38,41,41],
     [35,36,37,41,41,45,45,46],
     [36,37,38,42,42,46,46,47],
     [37,38,44,45,49,49,52,55]] := by decide

theorem cap_table : (List.range 19).map cap =
    [0,1,2,3,6,7,12,13,18,19,26,27,32,33,40,41,46,47,55] := by decide

theorem clipped (m M : Nat) : chart m M=chart m (min M 7) := by
  unfold chart
  rw [Nat.min_eq_left (Nat.min_le_right M 7)]

variable {i j m M N : Nat}

theorem rows (hi : i≤j) (hj : j≤18) (M : Nat) : chart i M ≤ chart j M := by
  have he : ∀ a : Fin 18, ∀ b : Fin 8,
      chart a.val b.val≤chart (a.val+1) b.val := by decide
  induction j with
  | zero =>
    rw [show i=0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hl
    · exact Nat.le_refl _
    · apply Nat.le_trans (ih (by omega) (by omega))
      rw [clipped j M,clipped (j+1) M]
      exact he ⟨j,by omega⟩ ⟨_,by omega⟩

theorem cols (hm : m≤18) (hn : M≤N) : chart m M ≤ chart m N := by
  have he : ∀ a : Fin 19, ∀ b : Fin 7,
      chart a.val b.val≤chart a.val (b.val+1) := by decide
  induction N with
  | zero =>
    rw [show M=0 by omega]
    exact Nat.le_refl _
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hl
    · exact Nat.le_refl _
    · apply Nat.le_trans (ih (by omega))
      by_cases h : N<7
      · exact he ⟨_,by omega⟩ ⟨N,h⟩
      · unfold chart
        rw [Nat.min_eq_right (by omega : 7≤N),Nat.min_eq_right (by omega : 7≤N+1)]
        exact Nat.le_refl _

theorem chart_mono (hi : i≤j) (hj : j≤18) (hn : M≤N) :
    chart i M ≤ chart j N :=
  Nat.le_trans (rows hi hj M) (cols hj hn)

theorem bounded (hm : m≤18) (M : Nat) : chart m M ≤ cap m := by
  rw [clipped m M]
  exact cols hm (Nat.min_le_right _ _)

theorem ink_threshold (hm : m≤18) (M : Nat) :
    chart m M=cap m ↔ ink m≤M := by
  have he : ∀ a : Fin 19, ∀ b : Fin 8,
      chart a.val b.val=cap a.val ↔ ink a.val≤b.val := by decide
  rw [clipped m M,he ⟨m,by omega⟩ ⟨min M 7,by omega⟩]
  simp only [ink]
  omega

end LangtonsAnt.RangePower.Root.TraceBook
