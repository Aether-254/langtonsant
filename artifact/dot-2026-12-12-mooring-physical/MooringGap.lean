import MooringRevenue

/-!
# First arrivals at the two boundaries of a clear gap

The arrival at the lower boundary is included in the
subwindow; the upper arrival is not queried in that subwindow.
Neither boundary column needs to be clear on the initial board.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def Hit (s : State) (U : Int) (i : Nat) :=
  x s i=U ∧ ∀ t<i, x s t<U

def Clear (s : State) (N : Nat) (U V : Int) :=
  ∀ t<N, s.board (run s t).pos=true → U<x s t → x s t<V → False

theorem start (s : State) : Hit s s.pos.1 0 :=
  ⟨rfl,fun t g => False.elim (Nat.not_lt_zero t g)⟩

theorem Hit.home (m : Hit s U i) : s.pos.1≤U := by
  cases i with
  | zero => exact Int.le_of_eq m.1
  | succ i => exact Int.le_of_lt (m.2 0 (Nat.succ_pos _))

theorem Hit.ordered (m : Hit s U i) (n : Hit s V j) (h : U<V) : i<j := by
  by_cases d : i=j
  · rw [d] at m
    have a := m.1
    have b := n.1
    omega
  by_cases y : j<i
  · have a := m.2 j y
    have b := n.1
    omega
  omega

theorem Clear.restart (c : Clear s N U V)
    (m : Hit s U i) (n : Hit s V j) (l : j≤N) :
    Below Prod.fst (run s i) (j-i) := by
  intro k e z
  unfold height
  rw [←run_add] at z ⊢
  change x s (i+k)≤x s i
  rw [m.1]
  apply Int.le_of_not_gt
  intro y
  have w : ∀ t<i, (run s t).pos≠(run s (i+k)).pos := by
    intro t d g
    have h := m.2 t d
    unfold x at h y
    rw [g] at h;omega
  rw [board_unchanged_of_avoids _ _ _ w] at z
  exact c _ (by omega) z y (n.2 _ (by omega))

theorem Clear.charge (a : FreshBill) (c : Clear s N U V) (h : U<V)
    (m : Hit s U i) (n : Hit s V j) (l : j≤N) :
    flux s s.pos.1 i + fee (V-U).toNat≤flux s s.pos.1 j := by
  have k := m.ordered n h
  have z := single a (c.restart m n l)
  have y : gain (run s i) (j-i)=(V-U).toNat := by
    unfold gain x
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt k)]
    change (x s j-x s i).toNat=_
    rw [n.1,m.1]
  rw [y] at z
  change fee _≤flux (run s i) (x s i) _ at z
  rw [m.1] at z
  have w := wider (run s i) (j-i) m.home
  have q := add s s.pos.1 i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt k)] at q
  omega

#print axioms start
#print axioms Hit.home
#print axioms Hit.ordered
#print axioms Clear.restart
#print axioms Clear.charge
end LangtonsAnt.Foreland.Mooring
