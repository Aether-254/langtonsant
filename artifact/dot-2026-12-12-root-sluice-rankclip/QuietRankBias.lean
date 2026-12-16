import QuietRankPieces

/-!
# Geometric meaning of the one-sided corrections

The bias is exactly the number of selected changes opposite
the current head's checker sign. The extra suffix allowance
is zero unless the current head itself is selected.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue hue part total same_hue part_lengths)
noncomputable section

def opposite (s : State) (n : Nat) (p : Point) :=
  decide (checkerSign p≠checkerSign (run s n).pos)

def mismatch (s : State) (n : Nat) (xs : List Point) :=
  (xs.filter (opposite s n)).length

def current (s : State) (n : Nat) (xs : List Point) :=
  if (run s n).pos∈xs then (part (hue (run s n).pos) xs).length else 0

variable {s : State} {xs : List Point} {n i : Nat} {C : Hue} {p : Point}

theorem travel (s : State) (n : Nat) :
    ((run s n).pos.1+(run s n).pos.2)%2=(s.pos.1+s.pos.2+(n:Int))%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ]
    have h : (step (run s n)).pos=move (run s n).pos (step (run s n)).dir := rfl
    rw [h]
    cases (step (run s n)).dir <;> simp only [move] <;> omega

theorem sign (hh : s.board p≠(run s n).board p) :
    opposite s n p=true ↔ odd n (phase s (hue p))=1 := by
  obtain ⟨i,_,_,rfl⟩ := HueArea.contact (Nat.zero_le n) hh
  rw [←query (s:=s) (i:=i) rfl]
  have := travel s i
  have := travel s n
  unfold opposite
  rw [decide_eq_true_eq]
  unfold checkerSign odd
  split <;> split <;> omega

theorem tally (hb : ∀ p∈xs, s.board p≠(run s n).board p) (C : Hue) :
    (part C (xs.filter (opposite s n))).length=
      (part C xs).length*odd n (phase s C) := by
  have hm (p : Point) (hp : p∈part C xs) :
      opposite s n p=true ↔ odd n (phase s C)=1 := by
    have he : hue p=C := of_decide_eq_true (List.mem_filter.mp hp).2
    rw [←he]
    exact sign (hb p (List.mem_filter.mp hp).1)
  have hc : part C (xs.filter (opposite s n))=(part C xs).filter (opposite s n) := by
    simp only [part,List.filter_filter,Bool.and_comm]
  rw [hc]
  by_cases hh : odd n (phase s C)=1
  · rw [List.filter_eq_self.mpr (fun p hp => (hm p hp).mpr hh),hh,Nat.mul_one]
  rw [List.filter_eq_nil_iff.mpr (fun p hp he => hh ((hm p hp).mp he)),
    show odd n (phase s C)=0 by unfold odd at *;omega]
  simp

theorem bias_eq (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    bias s n xs=mismatch s n xs := by
  rw [mismatch,←part_lengths]
  exact congrArg total (funext fun C => (tally hb C).symm)

theorem head_eq (s : State) (n : Nat) (xs : List Point) :
    headFee s n xs=2*current s n xs := by
  have ht (C : Hue) : (run s n).pos∈part C xs ↔
      (run s n).pos∈xs ∧ hue (run s n).pos=C := by simp [part]
  obtain ⟨a,b,hp⟩ : ∃ a b, hue (run s n).pos=(a,b) := ⟨_,_,rfl⟩
  unfold headFee total extra current
  cases a <;> cases b <;> by_cases he : (run s n).pos∈xs <;>
    simp [ht,he,hp] <;> omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankClip
