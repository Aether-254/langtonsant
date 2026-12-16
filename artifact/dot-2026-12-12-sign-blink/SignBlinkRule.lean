import SignTraceGrid

/-!
# No temporary gain of a coincidence

For a fixed pair of query times, observe equality under simultaneous
P-shifts. We forbid a 0,1,0 SUBSEQUENCE, not only three successive
entries. Equivalently, whenever adjacent entries change from 0 to 1
the equality is permanent at every later shift. A 1,0,1 subsequence
is permitted; its last equality can never again be lost.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

def Meets (s : State) (i j : Nat) := (run s i).pos=(run s j).pos

def NoPulse (s : State) (T P : Nat) : Prop :=
  ∀ i j, T≤i → T≤j → ¬Meets s i j →
    ∀ a b, P∣a → P∣b → Meets s (i+a) (j+a) → Meets s (i+a+b) (j+a+b)

def Gains (s : State) (T P : Nat) : Prop :=
  ∀ i j, T≤i → T≤j → ¬Meets s i j → Meets s (i+P) (j+P) →
    ∀ b, P∣b → Meets s (i+P+b) (j+P+b)

def Reverse (s : State) (T P : Nat) : Prop :=
  ∀ i j, T≤i → T≤j → Meets s (i+P) (j+P) → Meets s i j

variable {s : State} {T P i j a b : Nat}

theorem gains : NoPulse s T P ↔ Gains s T P := by
  constructor
  · exact fun h i j hi hj hn he b hb => h i j hi hj hn P b (Nat.dvd_refl _) hb he
  intro h i j hi hj hn a b ha hb he
  obtain ⟨k,rfl⟩ := ha
  induction k generalizing b with
  | zero => simp only [Nat.mul_zero,Nat.add_zero] at he;exact (hn he).elim
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc j] at he ⊢
    by_cases hm : Meets s (i+P*k) (j+P*k)
    · rw [Nat.add_assoc (i+P*k),Nat.add_assoc (j+P*k)]
      exact ih _ (Nat.dvd_add (Nat.dvd_refl _) hb) hm
    exact h _ _ (by omega) (by omega) hm he b hb

theorem from_forward (h : Forward s T P) : NoPulse s T P := by
  intro i j hi hj _ a b _ hb he
  exact push h (by omega) (by omega) he hb

theorem from_reverse (h : Reverse s T P) : NoPulse s T P :=
  gains.mpr fun i j hi hj hn he => (hn (h i j hi hj he)).elim

theorem permanent (h : NoPulse s T P) (hi : T≤i) (hj : T≤j)
    (hb : P∣b) (hm : ¬Meets s (i+a) (j+a))
    (hu : Meets s (i+a+b) (j+a+b)) (d : Nat) (hd : P∣d) :
    Meets s (i+a+b+d) (j+a+b+d) :=
  h _ _ (by omega) (by omega) hm b d hb hd hu

end LangtonsAnt.SignTrace.Grid.Blink
