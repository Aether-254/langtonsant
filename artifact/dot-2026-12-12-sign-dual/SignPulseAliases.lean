import SignTracePulse

/-!
# Every ambiguity of a single standard reset-delay reading

Inside a 104-cycle the delay is weakly decreasing except for
the rise at 32. The low and high ranges on the two sides are
disjoint. Any two equal entries therefore bound a whole flat run.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def Flat (i : Nat) := i=14 ∨ i=15 ∨ i=24 ∨ i=33 ∨ i=34

variable {i j n : Nat}

theorem mod_lag (n : Nat) : lag (n%104)=lag n := by unfold lag;rw [Nat.mod_mod]

theorem side (n : Nat) : lag n≤183 ↔ n%104≤32 := by
  rw [lag,cut]
  repeat' first | omega | split

theorem adjacent (n : Nat) :
    lag (n+1)=lag n ↔ Flat (n%104) := by
  have hh := (edges n).2.2
  unfold jump at hh
  unfold Flat
  omega

theorem monotone (h : i≤j) (hj : j<104) (hh : j≤32 ∨ 32<i) :
    lag j≤lag i := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    change i≤k at hk
    have he := ih (by omega) (by omega)
    have hp := formula k
    rw [jump,Nat.mod_eq_of_lt (by omega : k<104),code] at hp
    rw [Nat.succ_eq_add_one]
    repeat' first | omega | split at hp

theorem collision (h : i<j) (hj : j<104) (he : lag i=lag j) :
    Flat i ∧ Flat (j-1) := by
  have ha := side i
  have hb := side j
  rw [Nat.mod_eq_of_lt (by omega : i<104)] at ha
  rw [Nat.mod_eq_of_lt hj] at hb
  have hs : j≤32 ∨ 32<i := by omega
  have h₀ := monotone (Nat.le_succ i) (by omega) (by omega)
  rw [Nat.succ_eq_add_one] at h₀
  have h₁ := monotone (show i+1≤j by omega) hj (by omega)
  have h₂ := monotone (show i≤j-1 by omega) (by omega) (by omega)
  have h₃ := monotone (show j-1≤j by omega) hj (by omega)
  have hd : lag (j-1+1)=lag (j-1) := by rw [show j-1+1=j by omega];omega
  have hl := (adjacent i).mp (by omega)
  have hr := (adjacent _).mp hd
  rw [Nat.mod_eq_of_lt (by omega : i<104)] at hl
  rw [Nat.mod_eq_of_lt (by omega : j-1<104)] at hr
  exact ⟨hl,hr⟩

theorem interval (h : i<j) (hj : j<104) (he : lag i=lag j) :
    14≤i ∧ j≤35 := by
  obtain ⟨hi,hk⟩ := collision h hj he
  unfold Flat at *
  omega

end LangtonsAnt.SignTrace.Pulse.Decode
