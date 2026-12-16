import QuietHuePair

/-!
# Rebate for untouched differences

Throughout the n+1 snapshots, the set of differences outside
the sites of the n queries is constant. Its contribution to
the endpoint sum is counted twice but never needs transmitting.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open Pigment.Chronicle (sites total)
open HueMarks (mark cost mask)
open XorArea (support)

def footprint (s : State) (a n : Nat) := sites (run s a) n

def inside (s : State) (a n i : Nat) :=
  ((footprint s a n).map (mark s (a+i))).count true

def outside (s : State) (a n i : Nat) :=
  (support s (a+i)).filter fun p => decide (p∉footprint s a n)

def rebate (s : State) (a n : Nat) := (outside s a n 0).length

def bill (s : State) (a n : Nat) := inside s a n 0+inside s a n n

variable {s : State} {a n i : Nat} {p : Point}

theorem unchanged (hp : p∉footprint s a n) (hi : i≤n) :
    mark s (a+i) p=mark s a p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : (run s (a+i)).pos≠p := by
      intro h
      rw [run_add] at h
      exact hp (Pigment.Chronicle.mem_sites.mpr ⟨i,by omega,h⟩)
    rw [←Nat.add_assoc,HueMarks.progress,ite_eq_right hh,ih (by omega)]

theorem constant (hi : i≤n) (p : Point) :
    p∈outside s a n i ↔ p∈outside s a n 0 := by
  simp only [outside,List.mem_filter,decide_eq_true_eq,Nat.add_zero]
  by_cases hp : p∈footprint s a n
  · simp [hp]
  have hh := unchanged (s:=s) (a:=a) hp hi
  simp only [mark,decide_eq_decide] at hh
  rw [hh]

theorem same_length (hi : i≤n) :
    (outside s a n i).length=rebate s a n := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset ((XorArea.nodup _ _).filter _)
    exact fun {_} h => (constant hi _).mp h
  apply List.Nodup.length_le_of_subset ((XorArea.nodup _ _).filter _)
  exact fun {_} h => (constant hi _).mpr h

theorem intersection (s : State) (a n i : Nat) :
    inside s a n i=((support s (a+i)).filter fun p => decide (p∈footprint s a n)).length := by
  rw [inside,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset ((Pigment.Chronicle.distinct_sites _ _).filter _)
    intro p hp
    obtain ⟨hs,hm⟩ := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨by simpa [mark] using hm,decide_eq_true hs⟩
  apply List.Nodup.length_le_of_subset ((XorArea.nodup _ _).filter _)
  intro p hp
  obtain ⟨hs,hm⟩ := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨of_decide_eq_true hm,by simp [mark,hs]⟩

theorem partition (hi : i≤n) :
    inside s a n i+rebate s a n=cost s (a+i) := by
  rw [intersection,←same_length hi,outside,cost]
  generalize support s (a+i)=xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases hp : p∈footprint s a n <;> simp [hp] at ih ⊢ <;> omega

theorem refund (s : State) (a n : Nat) :
    bill s a n+2*rebate s a n=cost s a+cost s (a+n) := by
  have hl := partition (s:=s) (a:=a) (Nat.zero_le n)
  have hr := partition (s:=s) (a:=a) (Nat.le_refl n)
  rw [Nat.add_zero] at hl
  unfold bill
  omega

theorem marked (s : State) (a n : Nat) :
    bill s a n=(mask s a n false).count true+(mask s a n true).count true := rfl

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
