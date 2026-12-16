import QuietHueEight

/-!
# Clock slots in an arbitrary half-open bracket

A transition with query time j occurs between snapshots j and
j+1. The four possible hues cycle once every four transitions.
Count their slots directly; no coordinates or turns are needed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open RangePower.Root.Phase (Hue)
open HueDecode (Clock Counts phase channel wheel)

def position (o : Clock) (j : Nat) (C : Hue) := (j+3-phase o C)/4

def slots (o : Clock) (a n : Nat) (C : Hue) :=
  position o (a+n) C-position o a C

theorem inverse (o : Clock) (j : Nat) : phase o (channel o j)=j%4 := by
  unfold channel
  obtain ⟨⟨x,y⟩,v⟩ := o
  have hh : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hh with h|h|h|h <;> rw [h] <;> cases x <;> cases y <;> cases v <;> decide

theorem occupied (o : Clock) (j : Nat) (C : Hue) :
    channel o j=C ↔ j%4=phase o C := by
  constructor
  · rintro rfl
    exact (inverse _ _).symm
  intro h
  rw [channel,h,HueEight.index]

theorem clock_range (o : Clock) (C : Hue) : phase o C≤3 := by
  have := (HueDecode.range o 0 C).2.2
  omega

theorem tick (o : Clock) (j : Nat) (C : Hue) :
    position o (j+1) C=position o j C+(if channel o j=C then 1 else 0) := by
  simp only [occupied]
  have := clock_range o C
  unfold position
  split <;> omega

theorem prepend (o : Clock) (a n : Nat) (C : Hue) :
    slots o a (n+1) C=slots o (a+1) n C+(if channel o a=C then 1 else 0) := by
  have ht := tick o a C
  have hh : position o (a+1) C≤position o (a+1+n) C := by unfold position;omega
  unfold slots
  rw [show a+(n+1)=a+1+n by omega]
  omega

theorem sizes (o : Clock) (a n : Nat) (C : Hue) :
    n/4≤slots o a n C ∧ slots o a n C≤(n+3)/4 := by
  have := clock_range o C
  unfold slots position
  omega

theorem partition (o : Clock) (a n : Nat) : HueDecode.sum (slots o a n)=n := by
  induction n generalizing a with
  | zero => simp [HueDecode.sum,slots]
  | succ n ih =>
    have hh := ih (a+1)
    unfold HueDecode.sum at hh ⊢
    obtain ⟨⟨x,y⟩,he⟩ : ∃ C : Hue, channel o a=C := ⟨_,rfl⟩
    cases x <;> cases y <;> simp [prepend,he] <;> omega

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
