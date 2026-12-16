import SignTraceBlink

/-!
# Separate starts for separate horizons

Local control is a universal quantifier over horizons followed by an
existential start. It is not the full metric law with one common start.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Ordered (s : State) (P n T : Nat) :=
  ∀ i d, T≤i → d<n → (Hit s i d ↔ Hit s (i+P) d)

def Fixed (s : State) (P d : Nat) :=
  ∃ T, ∀ i, T≤i → (Hit s i d ↔ Hit s (i+P) d)

def Stable (s : State) (P : Nat) :=
  ∀ n, ∃ T, Strip s s T (T+P) n

variable {s : State} {T P n d : Nat}

theorem at_start : Strip s s T (T+P) n ↔ Ordered s P n T := by
  rw [window]
  constructor
  · intro h i j hi hj
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    rw [show T+a+P=T+P+a by omega]
    exact h _ _ hj
  intro h a j hj
  rw [show T+P+a=T+a+P by omega]
  exact h _ _ (by omega) hj

theorem finite : Stable s P ↔ ∀ d, Fixed s P d := by
  constructor
  · intro h d
    obtain ⟨T,ht⟩ := h (d+1)
    exact ⟨T,fun i hi => at_start.mp ht i d hi (by omega)⟩
  intro h n
  induction n with
  | zero => exact ⟨0,at_start.mpr (by intro i d hi hd;omega)⟩
  | succ n ih =>
    obtain ⟨U,hu⟩ := ih
    obtain ⟨V,hv⟩ := h n
    refine ⟨max U V,at_start.mpr ?_⟩
    intro i d hi hd
    by_cases he : d=n
    · rw [he]
      exact hv _ (by omega)
    exact at_start.mp hu i d (by omega) (by omega)

theorem iterate {i a : Nat}
    (h : ∀ k, T≤k → (Hit s k d ↔ Hit s (k+P) d)) (hi : T≤i) (ha : P∣a) :
    Hit s i d ↔ Hit s (i+a) d := by
  obtain ⟨k,rfl⟩ := ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _ (by omega))

theorem from_full (h : Equal s s T (T+P)) : Stable s P :=
  fun n => ⟨T,strips.mp h n⟩

end LangtonsAnt.SignTrace.Grid.Local
