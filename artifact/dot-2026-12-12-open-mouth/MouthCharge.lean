import StripLeakBound

/-!
# Returns through an open horizontal cut

Choose a five-column pocket above a cut Y, between heights Y and Y+H−1.
The ant can spend arbitrary time below Y; only positions on or above
the cut and outside this pocket incur a penalty. This includes all
visits past the far boundary Y+H.
-/

namespace LangtonsAnt.Mouth

open StripFour (cross)
open StripFive (Slot fee charge charge_length)
open StripFive.Leak (tape tape_count tape_same tape_cross row_charge tax debit inside)

noncomputable section
open scoped Classical

def times (f : Point → Prop) (s : State) (n : Nat) : List Nat :=
  (List.range n).filter fun i => decide (f (run s i).pos)

def tally (f : Point → Prop) (s : State) (n : Nat) : Nat := (times f s n).length

theorem tally_step (f : Point → Prop) (s : State) (n : Nat) :
    tally f s (n+1) = tally f (step s) n + if f s.pos then 1 else 0 := by
  have he : (fun i => decide (f (run s i).pos)) ∘ Nat.succ =
      (fun i => decide (f (run (step s) i).pos)) := by
    funext i
    change decide (f (run s (i+1)).pos)=_
    rw [Nat.add_comm i 1,run_add]
    rfl
  unfold tally times
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map,he,run_zero]
  by_cases h : f s.pos <;> simp [h]

theorem tally_mono {f g : Point → Prop} (h : ∀ p, f p → g p) (s : State) (n : Nat) :
    tally f s n ≤ tally g s n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [tally_step,tally_step]
    specialize h s.pos
    by_cases e : f s.pos
    · rw [ite_eq_left e,ite_eq_left (h e)]
      omega
    rw [ite_eq_right e]
    split <;> omega

theorem tally_le {f g h : Point → Prop} (hc : ∀ p, f p → g p ∨ h p)
    (s : State) (n : Nat) : tally f s n ≤ tally g s n + tally h s n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [tally_step,tally_step,tally_step]
    by_cases he : f s.pos
    · rcases hc _ he with hh|hh
      · rw [ite_eq_left hh]
        split <;> split <;> omega
      · rw [ite_eq_left hh]
        split <;> split <;> omega
    rw [ite_eq_right he]
    split <;> split <;> omega

def miss (X Y : Int) (W H : Nat) (p : Point) : Prop :=
  Y≤p.2 ∧ (p.1<X ∨ X+W≤p.1 ∨ Y+H≤p.2)

def spill (X Y : Int) (W H : Nat) := tally (miss X Y W H)

variable {X Y : Int} {s : State} {n W H : Nat}

theorem spill_step (X Y : Int) (W H : Nat) (s : State) (n : Nat) :
    spill X Y W H s (n+1) = spill X Y W H (step s) n +
      if miss X Y W H s.pos then 1 else 0 :=
  tally_step _ _ _

theorem spill_split (X Y : Int) (H : Nat) (s : State) (n : Nat) :
    spill X Y 5 (H+1) s n = tax X Y s n + spill X (Y+1) 5 H s n := by
  unfold tax
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [spill_step,spill_step,debit,ih]
    split <;> split <;> split <;> simp only [miss,inside,decide_eq_true_eq] at * <;> omega

private theorem terminal (X Y : Int) (s : State) (n : Nat) :
    (s.pos.2<Y → charge (tape X Y s n) ≤ 5*spill X Y 5 0 s n) ∧
    (Y≤s.pos.2 → ∀ a, charge (a::tape X Y s n) ≤ 5*spill X Y 5 0 s n) := by
  induction n generalizing s with
  | zero => simp [tape,charge]
  | succ n ih =>
    have hi := ih (step s)
    rw [spill_step]
    by_cases h₀ : s.pos.2<Y
    · have hn : ¬miss X Y 5 0 s.pos := by unfold miss; omega
      rw [ite_eq_right hn,Nat.add_zero]
      refine ⟨fun _ => ?_,by omega⟩
      by_cases h₁ : (step s).pos.2<Y
      · rw [tape_same (by unfold cross; omega)]
        exact hi.1 h₁
      rw [tape_cross (by unfold cross; omega)]
      exact hi.2 (by omega) _
    have hn : miss X Y 5 0 s.pos := by unfold miss; omega
    rw [ite_eq_left hn]
    refine ⟨by omega,?_⟩
    intro _ a
    by_cases h₁ : (step s).pos.2<Y
    · rw [tape_cross (by unfold cross; omega),charge]
      have := hi.1 h₁
      have hf (x y : Slot) : fee x y≤5 := by cases x <;> cases y <;> decide
      have := hf a (StripFive.Leak.mark X s.pos.1)
      omega
    rw [tape_same (by unfold cross; omega)]
    have := hi.2 (by omega) a
    omega

theorem upper_charge (X : Int) (H n : Nat) (hy : s.pos.2<Y) :
    charge (tape X Y s n) ≤ 6*H + 11*spill X Y 5 H s n := by
  induction H generalizing Y with
  | zero => have := (terminal X Y s n).1 hy; omega
  | succ H ih =>
    have := ih (Y:=Y+1) (by omega)
    have := row_charge X n hy
    rw [spill_split]
    omega

def crossings (Y : Int) (s : State) (n : Nat) : Nat := (StripFour.word 0 Y s n).length

theorem length_eq (X Y : Int) (s : State) (n : Nat) :
    crossings Y s n = (tape X Y s n).length := by
  unfold crossings
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [StripFour.word,tape]
    split <;> simp only [List.length_cons,ih]

private theorem first_limit (X : Int) (H n : Nat) (hy : s.pos.2<Y) :
    crossings Y s n ≤ 12*H+1+22*spill X Y 5 H s n := by
  rw [length_eq X]
  have := charge_length (tape X Y s n)
  have := upper_charge X H n hy
  omega

theorem five (X Y : Int) (H : Nat) (s : State) (n : Nat) :
    crossings Y s n ≤ 12*H+2+22*spill X Y 5 H s n := by
  induction n generalizing s with
  | zero => simp [crossings,StripFour.word]
  | succ n ih =>
    by_cases h₀ : s.pos.2<Y
    · have := first_limit X H (n+1) h₀
      omega
    have hm : spill X Y 5 H (step s) n ≤ spill X Y 5 H s (n+1) := by
      rw [spill_step]
      omega
    unfold crossings
    by_cases h₁ : (step s).pos.2<Y
    · rw [StripFour.word_cross (by unfold cross; omega),List.length_cons]
      have h := first_limit X H n h₁
      unfold crossings at h
      omega
    rw [StripFour.word_same (by unfold cross; omega)]
    have h := ih (step s)
    unfold crossings at h
    omega

end
end LangtonsAnt.Mouth
