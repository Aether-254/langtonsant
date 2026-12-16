import BasinSpliceSignal

/-! Exact window gains. The terminal pose is not a query. -/
namespace LangtonsAnt.Basin.Splice
open Ripple.Fibre Spray

variable {m n : Nat}

theorem initial_range (hm : 2≤m) (hn : n≤period m) :
    volume (seed m) n = n-(if 4<n then 1 else 0) ∧
    initiallyBlack (seed m) n = (n-6)/2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hv,hb⟩ := ih (by omega)
    obtain ⟨hf,hc⟩ := start_window hm hn
    constructor
    · by_cases h : n=4
      · rw [(retained _ _).mpr (mt hf.mp (by omega)),hv]
        subst n;decide
      · rw [(counted _ _).mpr (hf.mpr h),hv]
        split <;> split <;> omega
    · rw [count_step,hb];simp only [hc];split <;> omega

theorem black_window (hm : 2≤m) (n : Nat) :
    initiallyBlack (seed m) (n+period m)=initiallyBlack (seed m) n+(m-1) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,(initial_range hm (Nat.le_refl _)).2,
      show initiallyBlack (seed m) 0=0 by rfl]
    unfold period;omega
  | succ n ih =>
    rw [show n.succ+period m=n+period m+1 by omega,count_step,count_step,repeat_black hm,ih]
    omega

theorem range_window (hm : 2≤m) (n : Nat) :
    volume (seed m) (n+period m)=volume (seed m) n+(2*m+2)+(if n≤3 then 1 else 0) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,(initial_range hm (Nat.le_refl _)).1,show volume (seed m) 0=0 by rfl]
    unfold period;simp;split <;> omega
  | succ n ih =>
    rw [show n.succ+period m=n+period m+1 by omega]
    by_cases hn : n=3
    · subst n
      have hf := (start_window hm (show 3<period m by unfold period;omega)).1.mpr (by decide)
      have hr : ¬Fresh (seed m) (3+period m) := by rw [repeat_fresh hm];omega
      rw [(retained _ _).mpr hr, (counted _ _).mpr hf,ih]
      simp;omega
    · have he : Fresh (seed m) (n+period m) ↔ Fresh (seed m) n := by
        rw [repeat_fresh hm];simp [hn]
      have := matched he
      split at ih <;> split <;> omega

theorem starts (hm : 2≤m) (T : Nat) :
    (∀ n,T≤n → volume (seed m) (n+period m)=volume (seed m) n+(2*m+2)) ↔ 4≤T := by
  simp only [range_window hm]
  constructor
  · intro h;have := h T (Nat.le_refl _);split at this <;> omega
  · intro h n hn;split <;> omega

theorem gain (hm : 2≤m) : Grows (volume (seed m)) (period m) (2*m+2) :=
  ⟨4,(starts hm 4).mpr (Nat.le_refl _)⟩

theorem pigment (hm : 2≤m) : Grows (initiallyBlack (seed m)) (period m) (m-1) :=
  ⟨0,fun n _ => black_window hm n⟩

theorem halves (hm : 2≤m) (T : Nat) :
    Gap.half (seed m) T (period m) 0=m+1 ∧ Gap.half (seed m) T (period m) 1=m+1 := by
  have hh : HighwayFrom (seed m) T (period m) (drift m) :=
    fun n _ => moves hm n (Nat.zero_le _)
  have hs := Gap.saturated hh (by unfold period;omega) (gain hm) (by rw [size hm])
  rwa [size hm] at hs

theorem infinite (hm : 2≤m) : ¬FiniteSupport (seed m).board := by
  intro hf
  have hh := Basin.discovery hf (moves hm) (by unfold period;omega) (gain hm)
  rw [size hm] at hh
  omega

end LangtonsAnt.Basin.Splice
