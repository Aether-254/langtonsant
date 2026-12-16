import SignKinkMotion
import SignKinkEdge

/-!
# The last disagreement-period mismatch

The translated raw bit comparison fails at 9976; the
initial-black reference cancels it. The earlier disagreement
comparison still fails at 9975, or at 9972 in the eighth case.
-/

namespace LangtonsAnt.SignTrace.Kink
open Onset (Clocks)

def observed (r : Nat) := signal (seed r).board (seed r)

def onset (r : Nat) := if r<7 then 2599-r else 2589

variable {r j a : Nat}

theorem alignment (r n : Nat) :
    observed r n=(readColor blank (7377+r+n) ^^
      (seed r).board (run blank (7377+r+n)).pos) := by
  rw [observed,signal,readColor,readColor,seed,←run_add]

theorem after (hr : r<8) {i : Nat} (hi : 9977≤7377+r+i) :
    observed r i=readColor blank (7377+r+i) := by
  rw [alignment,(last hr).2 _ hi,Bool.xor_false]

theorem mismatch (hr : r<8) (hj : j<5) :
    (observed r (2595-r+j+104)≠observed r (2595-r+j)) ↔
      j=0 ∨ j=3 ∧ r<7 := by
  rw [after hr (by omega),alignment,show 7377+r+(2595-r+j+104)=9972+j+104 by omega,
    show 7377+r+(2595-r+j)=9972+j by omega,(views hj).1,(views hj).2,recorded hr hj]
  unfold first second reference
  by_cases h : r<7
  · have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [h]
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [h]

theorem start_eq (hr : r<8) (ha : a<2600-r)
    (hc : Clocks (seed r) (seed r).board (2600-r) a (2600-r) 104 (-2,-2)) :
    a=onset r := by
  have hh : Repeats (observed r) a 104 := Onset.base hc.observed
  have first_bad {j : Nat} (hj : j<5) (he : j=0 ∨ j=3 ∧ r<7) : 2595-r+j<a :=
    Nat.lt_of_not_le fun hm => (mismatch hr hj).mpr he (hh _ hm)
  have he₀ := first_bad (j:=0) (by decide) (Or.inl rfl)
  apply Nat.le_antisymm
  · apply (Onset.least hc.observed _ hc.motion.pos).1
    intro n hn
    by_cases he : a≤n
    · exact hh n he
    let j := n-(2595-r)
    have hj : j<5 ∧ n=2595-r+j ∧ ¬(j=0 ∨ j=3 ∧ r<7) := by
      unfold j
      unfold onset at hn
      split at hn <;> omega
    change observed r (n+104)=observed r n
    rw [hj.2.1]
    exact Classical.byContradiction (fun hn' => hj.2.2 ((mismatch hr hj.1).mp hn'))
  rw [onset]
  split
  · rename_i hr'
    have := first_bad (j:=3) (by decide) (Or.inr ⟨rfl,hr'⟩)
    omega
  omega

theorem clocks (hr : r<8) :
    Clocks (seed r) (seed r).board (2600-r) (onset r) (2600-r) 104 (-2,-2) := by
  obtain ⟨a,ha,hc⟩ := cancellation hr
  rw [←start_eq hr ha hc]
  exact hc

end LangtonsAnt.SignTrace.Kink
