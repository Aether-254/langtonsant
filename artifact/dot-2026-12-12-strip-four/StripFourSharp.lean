import StripFourBound

/-!
# The cut bound is attained

Four columns, ten rows. The list records row masks from bottom to top,
with column zero in the least significant bit. The 185 transitions
cross the central cut 21 times.
-/

namespace LangtonsAnt.StripFour

def witness : State :=
  ⟨fun p => decide (0≤p.1 ∧ p.1≤3 ∧ 0≤p.2 ∧ p.2≤9) &&
    (([4,9,0,5,2,3,10,3,9,2] : List Nat)[p.2.toNat]?.getD 0).testBit p.1.toNat,
   (2,4),.west⟩

def stays (s : State) : Nat → Bool
  | 0 => decide (0≤s.pos.1 ∧ s.pos.1≤3 ∧ 0≤s.pos.2 ∧ s.pos.2≤9)
  | n+1 => decide (0≤s.pos.1 ∧ s.pos.1≤3 ∧ 0≤s.pos.2 ∧ s.pos.2≤9) && stays (step s) n

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem witness_checked :
    stays witness 185=true ∧ (word 0 5 witness 185).length=21 := by decide +kernel

theorem witness_finite : FiniteSupport witness.board := by
  refine ⟨(List.range 10).flatMap
    (fun j : Nat => [(0,(j:Int)),(1,(j:Int)),(2,(j:Int)),(3,(j:Int))]),?_⟩
  rintro ⟨x,y⟩ h
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at h
  apply List.mem_flatMap.mpr
  refine ⟨y.toNat,List.mem_range.mpr (by omega),?_⟩
  simp [Int.toNat_of_nonneg (show 0≤y by omega)]
  omega

theorem stays_sound {s : State} {n : Nat} (h : stays s n=true) :
    ∀ i, i≤n → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3 ∧
      0≤(run s i).pos.2 ∧ (run s i).pos.2≤9 := by
  induction n generalizing s with
  | zero =>
    intro i hi
    rw [show i=0 by omega,run_zero]
    exact of_decide_eq_true h
  | succ n ih =>
    rw [stays,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Nat.add_comm i 1,run_add]
      exact ih h.2 i (by omega)

theorem crossings_sharp :
    ∃ s : State, FiniteSupport s.board ∧ Band 0 s 185 ∧
      (∀ i, i≤185 → 0≤(run s i).pos.2 ∧ (run s i).pos.2≤9) ∧
      (word 0 5 s 185).length=21 := by
  have hh := stays_sound witness_checked.1
  exact ⟨witness,witness_finite,fun i hi => ⟨(hh i hi).1,(hh i hi).2.1⟩,
    fun i hi => (hh i hi).2.2,witness_checked.2⟩

end LangtonsAnt.StripFour
