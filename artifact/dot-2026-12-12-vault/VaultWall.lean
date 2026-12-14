import VaultWindow

/-!
# The exact cost of a compressed wall window

A cyclic unit walk starts at arbitrary phase and touches level zero.
Keep the phases of height < d. If C is the number of increasing steps
starting below d and R counts the outward crossings of its last cut,
then the number of kept phases is exactly 2C−R. Consequently the
four-tick-reserve clock fits H iff 2(C+R)+4 ≤ H. No global time bound
is needed.
-/
namespace LangtonsAnt.RankPorts.Vault

structure Wall where
  period : Nat
  cut : Nat
  cut_lt : cut < period
  height : Nat → Int
  depth : Nat
  above : depth ≤ height cut
  step : ∀ i, i < period → height (i+1) = height i + 1 ∨ height (i+1) = height i - 1
  cycle : height period = height 0

namespace Wall
variable (w : Wall)

def window : Window :=
  ⟨w.period,w.cut,w.cut_lt,fun i => decide (w.height i < w.depth),
    decide_eq_false (Int.not_lt.mpr w.above)⟩

def up (d i : Nat) := decide (w.height i < d ∧ w.height i < w.height (i+1))

def charge (d : Nat) := (List.range w.period).countP (w.up d)

def leave (i : Nat) := decide (w.height i < w.depth ∧ w.depth ≤ w.height (i+1))

theorem mem {i : Nat} :
    i ∈ w.window.live ↔ i < w.period ∧ w.height i < w.depth := by
  rw [Window.mem]
  change i < w.period ∧ decide (w.height i < w.depth) = true ↔ _
  exact and_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩

theorem exits_eq : w.window.exits = (List.range w.period).countP w.leave := by
  unfold Window.exits Window.live
  rw [List.countP_filter]
  apply List.countP_congr
  intro i hi
  have hp : i < w.period := List.mem_range.mp hi
  have he : w.height (w.window.next i) = w.height (i+1) := by
    change w.height ((i+1)%w.period) = _
    by_cases h : i+1 < w.period
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i+1=w.period by omega,Nat.mod_self,w.cycle]
  change ((!decide (w.height (w.window.next i) < w.depth)) &&
    decide (w.height i < w.depth)) = true ↔ _
  rw [he]
  simp only [leave,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

theorem length_eq : w.window.live.length =
    (List.range w.period).countP (fun i => decide (w.height i < w.depth)) := by
  rw [List.countP_eq_length_filter];rfl

private def level (d i : Nat) := min (w.height i) (d : Int)

theorem count (hd : 0 < w.depth) :
    w.window.live.length + w.window.exits = 2*w.charge w.depth := by
  have go (n : Nat) (hn : n ≤ w.period) :
      let l := List.range n
      (l.countP (fun i => decide (w.height i < w.depth)) : Int) + l.countP w.leave +
        w.level (w.depth-1) n =
        2*(l.countP (w.up w.depth) : Int) + w.level (w.depth-1) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      have h := w.step n (by omega)
      dsimp only at ih ⊢
      rw [List.range_succ]
      simp only [List.countP_append,List.countP_singleton,leave,up,level] at ih ⊢
      simp only [decide_eq_true_eq]
      split <;> split <;> split <;> omega
  have he := go w.period (Nat.le_refl _)
  dsimp only [level] at he
  rw [w.cycle] at he
  rw [w.length_eq,w.exits_eq,charge]
  omega

theorem last (hd : 0 < w.depth) :
    w.charge (w.depth-1) + w.window.exits = w.charge w.depth := by
  rw [w.exits_eq,charge,charge]
  suffices ∀ n, n ≤ w.period → (List.range n).countP (w.up (w.depth-1)) +
      (List.range n).countP w.leave = (List.range n).countP (w.up w.depth) from
    this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (by omega)
    have h := w.step n (by omega)
    rw [List.range_succ]
    simp only [List.countP_append,List.countP_singleton,leave,up,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> omega

theorem fits_iff (hd : 0 < w.depth) (H : Nat) :
    w.window.Fits H ↔ 2*(w.charge w.depth + w.window.exits) + 4 ≤ H := by
  have := w.count hd
  unfold Window.Fits
  omega

theorem small_of_charge (hd : 0 < w.depth) (hc : w.charge w.depth ≤ 38) :
    w.window.live.length ≤ 76 := by have := w.count hd;omega

private theorem slope (d i j : Nat) (hij : i ≤ j) (hj : j ≤ w.period) :
    w.level d j - w.level d i ≤
      ((List.range j).countP (w.up d) : Int) - (List.range i).countP (w.up d) := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i;omega
    specialize ih (by omega) (by omega)
    have h := w.step j (by omega)
    rw [List.range_succ]
    simp only [List.countP_append,List.countP_singleton,up,level,decide_eq_true_eq] at ih ⊢
    split <;> omega

theorem charge_floor (hz : ∃ i, i < w.period ∧ w.height i = 0) {d : Nat}
    (hd : d ≤ w.depth) : d ≤ w.charge d := by
  obtain ⟨i,hi,hz⟩ := hz
  have hc := w.cut_lt
  have he : w.level d w.cut = d := Int.min_eq_right (by have := w.above;omega)
  have h0 : w.level d i = 0 := by simp [level,hz];omega
  have hcy : w.level d w.period = w.level d 0 := by simp [level,cycle]
  have mono (j k : Nat) (hle : j ≤ k) :
      (List.range j).countP (w.up d) ≤ (List.range k).countP (w.up d) := by
    induction k with
    | zero => rw [show j=0 by omega];omega
    | succ k ih =>
      by_cases h : j = k+1
      · rw [h];omega
      specialize ih (by omega)
      rw [List.range_succ,List.countP_append];omega
  unfold charge
  by_cases h : i ≤ w.cut
  · have := w.slope d i w.cut h (by omega)
    have := mono w.cut w.period (by omega)
    omega
  · have := w.slope d 0 w.cut (by omega) (by omega)
    have := w.slope d i w.period (by omega) (by omega)
    have := mono w.cut i (by omega)
    omega

theorem fits_of_charge (hd : 0 < w.depth) (hz : ∃ i, i < w.period ∧ w.height i = 0)
    {H : Nat} (hc : 4*w.charge w.depth + 6 ≤ H + 2*w.depth) : w.window.Fits H := by
  rw [w.fits_iff hd]
  have := w.charge_floor hz (show w.depth-1 ≤ w.depth by omega)
  have := w.last hd
  omega

end Wall
end LangtonsAnt.RankPorts.Vault
