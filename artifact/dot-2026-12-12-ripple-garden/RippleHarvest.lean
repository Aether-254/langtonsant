import RippleSchedule

/-!
# Repetition of the fresh-visit signal

A query which is not new certifies the same one period later by
translating its earlier occurrence. A genuinely new query from time
86 onwards has weight at least two. Its translate has weight at least
six, outside all of the first block; any other prior occurrence would
translate back. Thus novelty repeats exactly on this tail.
-/
namespace LangtonsAnt.Ripple.Garden
set_option maxRecDepth 5000

theorem novel_iff (i : Nat) :
    novel i=true ↔ ∀ j, j<i → (run stem j).pos≠(run stem i).pos := by
  unfold novel
  simp only [decide_eq_true_eq,mem_roll,next_pos,not_exists,not_and]

theorem initial_height {i : Nat} (h : i<104) : weight (run stem i).pos≤5 := by
  have hs : (scan 18 86 (1,1) .north initial).sites=roll w 104 :=
    congrArg Snapshot.sites (scan_from 18)
  have ht := high_check
  rw [hs] at ht
  exact of_decide_eq_true (List.all_eq_true.mp ht _ (mem_roll.mpr ⟨i,h,next_pos i⟩))

theorem new_height {i : Nat} (hi : 86≤i) (h : novel i=true) :
    2≤weight (run stem i).pos := by
  have hh := envelope i (i:=i) (by omega)
  rcases List.mem_append.mp hh with hp|hp
  · have hm := of_decide_eq_true (List.all_eq_true.mp init_bound _ hp)
    rw [← init_state.2.2] at hm
    obtain ⟨j,hj,he⟩ := mem_roll.mp hm
    rw [next_pos] at he
    exact False.elim ((novel_iff i).mp h j (by omega) he)
  · exact ribs_high hp

theorem novel_period {i : Nat} (hi : 86≤i) : novel (i+104)=novel i := by
  have h : novel (i+104)=true ↔ novel i=true := by
    constructor
    · intro hh
      apply (novel_iff i).mpr
      intro j hj he
      apply (novel_iff _).mp hh (j+104) (by omega)
      rw [(stem_highway j (Nat.zero_le _)).1,(stem_highway i (Nat.zero_le _)).1,he]
    · intro hh
      apply (novel_iff _).mpr
      intro j hj he
      by_cases h₀ : j<104
      · have hl := initial_height h₀
        have hu := new_height hi hh
        rw [he,(stem_highway i (Nat.zero_le _)).1] at hl
        simp only [weight] at hl hu;omega
      · obtain ⟨k,rfl⟩ : ∃ k, j=k+104 := ⟨j-104,by omega⟩
        apply (novel_iff i).mp hh k (by omega)
        rw [(stem_highway k (Nat.zero_le _)).1,(stem_highway i (Nat.zero_le _)).1] at he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        exact Prod.ext (by omega) (by omega)
  cases ha : novel (i+104) <;> cases hb : novel i <;> simp [ha,hb] at h ⊢

theorem paid_exact {i : Nat} (hi : 86≤i) : bill w i=15 := by
  have hu := bill_le planted_light i
  have he : guess (signal planted) (key planted)=w := by
    rw [right_guess]
    funext j
    rw [canonical,normalize_readColor,planted_read]
    rfl
  rw [he] at hu
  exact Nat.le_antisymm hu (init_paid ▸ bill_mono w hi)

theorem growth (t : Nat) :
    (roll w (86+t+104)).length=(roll w (86+t)).length+22 := by
  induction t with
  | zero =>
    rw [Nat.add_zero,count_hits 104 86,table_ok,show timetable.length=22 by decide]
  | succ t ih =>
    rw [show 86+t.succ+104=86+t+104+1 by omega,step_length,
      show 86+t.succ=86+t+1 by omega,step_length (86+t),novel_period (by omega),ih]
    omega

end LangtonsAnt.Ripple.Garden
