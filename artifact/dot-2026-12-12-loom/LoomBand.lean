import LoomCross

/-!
# Linear range in a height band

Summing all horizontal cuts counts every vertical step. A bounded
height interval of length m has only m such cuts. The result bounds
range, not the distance to the initial row at the last time.
-/
namespace LangtonsAnt.Loom

def sum (A : Int) (f : Int → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sum A f m + f (A+(m+1:Nat))

theorem sum_bound (A : Int) (f : Int → Nat) (m c : Nat) (h : ∀ z, f z ≤ c) :
    sum A f m ≤ m*c := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [sum,Nat.succ_mul]
    exact Nat.add_le_add ih (h _)

theorem sum_step (A : Int) {f g : Int → Nat} (m : Nat) (h : ∀ z, f z ≤ g z) :
    sum A f m ≤ sum A g m ∧
    ∀ z, A < z → z ≤ A+m → f z < g z → sum A f m < sum A g m := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,fun z ha hz => by omega⟩
  | succ m ih =>
    rw [sum,sum]
    have hk := h (A+(m+1:Nat))
    refine ⟨Nat.add_le_add ih.1 hk,?_⟩
    intro z ha hz hf
    by_cases he : z = A+(m+1:Nat)
    · subst z
      exact Nat.add_lt_add_of_le_of_lt ih.1 hf
    · exact Nat.add_lt_add_of_lt_of_le (ih.2 z ha (by omega) hf) hk

def volume (A : Int) (m : Nat) (s : State) (n : Nat) :=
  sum A (fun Z => crossings Z s n) m

def parity (s : State) : Nat := if s.dir.horizontal then 1 else 0

theorem volume_step {A : Int} {m : Nat} {s : State}
    (ha : A ≤ s.pos.2 ∧ s.pos.2 ≤ A+m)
    (hb : A ≤ (step s).pos.2 ∧ (step s).pos.2 ≤ A+m) (n : Nat) :
    parity s + volume A m (step s) n ≤ volume A m s (n+1) := by
  have hh := sum_step A (f:=fun Z => crossings Z (step s) n)
    (g:=fun Z => crossings Z s (n+1)) m
    (fun Z => by rw [crossings];omega)
  cases hd : s.dir.horizontal
  · simp only [parity,hd,Bool.false_eq_true,ite_false,Nat.zero_add]
    exact hh.1
  · let Z := raw (step s)
    have he := (cross_raw hd Z).mpr rfl
    have ha' : A < Z := by unfold Across at he;omega
    have hb' : Z ≤ A+m := by unfold Across at he;omega
    have hlt : crossings Z (step s) n < crossings Z s (n+1) := by
      rw [crossings,ite_eq_left he];omega
    have hs : volume A m (step s) n < volume A m s (n+1) := hh.2 Z ha' hb' hlt
    simp only [parity,hd,ite_true]
    omega

theorem volume_lower {s : State} {n m : Nat} {A : Int}
    (hy : ∀ k, k≤n → A ≤ (run s k).pos.2 ∧ (run s k).pos.2 ≤ A+m) :
    n + parity s ≤ 2*volume A m s n + 1 := by
  induction n generalizing s with
  | zero => unfold parity;split <;> omega
  | succ n ih =>
    have hb := volume_step (s:=s) (hy 0 (by omega)) (hy 1 (by omega)) n
    have hc := ih (s:=step s) (fun k hk => by
      change A ≤ (run (run s 1) k).pos.2 ∧ (run (run s 1) k).pos.2 ≤ A+m
      rw [← run_add]
      exact hy _ (by omega))
    have hp : parity (step s)+parity s=1 := by
      cases hd : s.dir.horizontal <;> simp [parity,axis,hd]
    omega

/-- A trace in four columns and m+1 rows, including both endpoint
positions. Starting with a horizontal heading saves the final +1. -/
theorem band {s : State} {L A : Int} {n m : Nat} (hw : Strip L s n)
    (hy : ∀ k, k≤n → A ≤ (run s k).pos.2 ∧ (run s k).pos.2 ≤ A+m) :
    n + parity s ≤ 42*m + 1 := by
  have hu : volume A m s n ≤ m*21 := sum_bound A _ _ 21 (twenty_one hw)
  have hl := volume_lower hy
  omega

end LangtonsAnt.Loom
