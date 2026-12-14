import NotchLargeCheck00
import NotchLargeCheck01
import NotchLargeCheck02
import NotchLargeCheck03
import NotchLargeCheck04
import NotchLargeCheck05
import NotchLargeCheck06
import NotchLargeCheck07
import NotchLargeCheck08
import NotchLargeCheck09
import NotchLargeCheck10
import NotchLargeCheck11
import NotchLargeCheck12
import NotchLargeCheck13
import NotchLargeCheck14
import NotchLargeField

/-! ## Coverage of the 32 placements in the phase window -/
namespace LangtonsAnt.LowBlack.WideNotch

private theorem col1 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 9) : launch 1 y = true := by
  have h : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Shard11.done
  · exact Shard12.done
  · exact Shard13.done
  · exact Shard14.done
  · exact Shard15.done
  · exact Shard16.done
  · exact Shard17.done
  · exact Shard18.done
  · exact Shard19.done

private theorem col2 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 9) : launch 2 y = true := by
  have h : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Shard21.done
  · exact Shard22.done
  · exact Shard23.done
  · exact Shard24.done
  · exact Shard25.done
  · exact Shard26.done
  · exact Shard27.done
  · exact Shard28.done
  · exact Shard29.done

private theorem col3 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 3 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard31.done
  · exact Shard32.done

private theorem col4 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 4 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard41.done
  · exact Shard42.done

private theorem col5 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 5 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard51.done
  · exact Shard52.done

private theorem col6 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 6 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard61.done
  · exact Shard62.done

private theorem col7 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 7 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard71.done
  · exact Shard72.done

private theorem col8 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 8 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard81.done
  · exact Shard82.done

private theorem col9 (y : Nat) (hy : 1 ≤ y ∧ y ≤ 2) : launch 9 y = true := by
  have h : y = 1 ∨ y = 2 := by omega
  rcases h with rfl | rfl
  · exact Shard91.done
  · exact Shard92.done

theorem certified : Certified := by
  intro c hc
  have h : 1 ≤ xi c ∧ xi c ≤ 9 ∧ 1 ≤ yi c ∧ yi c ≤ 9 ∧ (xi c ≤ 2 ∨ yi c ≤ 2) := by
    unfold Corner at hc
    unfold xi yi
    omega
  have hx : xi c = 1 ∨ xi c = 2 ∨ xi c = 3 ∨ xi c = 4 ∨ xi c = 5 ∨ xi c = 6 ∨ xi c = 7 ∨ xi c = 8 ∨ xi c = 9 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx
  · rw [hx];exact col1 _ (by omega)
  · rw [hx];exact col2 _ (by omega)
  · rw [hx];exact col3 _ (by omega)
  · rw [hx];exact col4 _ (by omega)
  · rw [hx];exact col5 _ (by omega)
  · rw [hx];exact col6 _ (by omega)
  · rw [hx];exact col7 _ (by omega)
  · rw [hx];exact col8 _ (by omega)
  · rw [hx];exact col9 _ (by omega)

end LangtonsAnt.LowBlack.WideNotch
