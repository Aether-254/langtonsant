import SignTraceDecide
import BlankHighway

/-!
# A symbolic check on every late blank-orbit input

No large reduction of the executable function is needed:
the already certified blank highway and its signed balance
determine all these verdicts.
-/

namespace LangtonsAnt.SignTrace.AffineCheck

variable {s : State} {T U P : Nat} {d : Int}

theorem scale (h : Affine s T P d) (m : Nat) : Affine s T (P*m) ((m:Int)*d) := by
  induction m with
  | zero => simp [Affine]
  | succ m ih =>
    intro i hi
    have hl := ih i hi
    have hr := h (i+P*m) (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem later (h : Affine s T P d) (hu : T≤U) : Affine s U P d :=
  fun i hi => h i (Nat.le_trans hu hi)

theorem blank_step : Affine blank 12080 104 12 := by
  have hs : Repeats (signal blank.board blank) 12080 104 := by
    change Repeats (signal plain blank) 12080 104
    rw [reads]
    exact fun _ hi => blank_highway.reads_periodic hi
  obtain ⟨d,h⟩ := affine_iff.mpr hs
  have he := h 12080 (Nat.le_refl _)
  have hw : (fun j => signal blank.board blank (12080+j))=certifiedColor := by
    funext j
    change signal plain blank _=_
    rw [reads,blank_standard.2,standardColor_eq_certifiedColor]
  rw [sum,hw,standard_word_growthInt] at he
  exact he.symm ▸ h

theorem blank_yes (ht : 12080≤T) (m : Nat) :
    solve finiteBlank T (104*m)=some ((m:Int)*12) := by
  apply solve_iff.mpr
  rw [finiteBlank_toState]
  exact later (scale blank_step m) ht

theorem blank_no (hn : ¬104∣P) (T : Nat) : solve finiteBlank T P=none := by
  apply rejected.mpr
  rintro ⟨d,h⟩
  rw [finiteBlank_toState] at h
  exact hn ((diagonal finiteBlank.finiteSupport blank_highway (by unfold DiagonalDrift;decide)).mp ⟨T,d,h⟩)

theorem blank_result (ht : 12080≤T) (P : Nat) :
    solve finiteBlank T P=(if 104∣P then some (((P/104:Nat):Int)*12) else none) := by
  split
  · rename_i hd
    have hh := blank_yes ht (P/104)
    rw [Nat.mul_div_cancel' hd] at hh
    exact hh
  exact blank_no (by assumption) T

end LangtonsAnt.SignTrace.AffineCheck
