import SignGridCell

/-!
# Exact boundary for a moving triangular window

Lengths 0 through n at *every* offset give every query coincidence
at separation strictly below n, and conversely. Only after quantifying
over all n do we get agreement of the whole infinite partition.
-/

namespace LangtonsAnt.SignTrace.Grid

def Strip (s z : State) (T U n : Nat) :=
  ∀ a j, j≤n → H s (T+a) j=H z (U+a) j

def Short (s z : State) (T U n : Nat) :=
  ∀ a j, j<n → (Hit s (T+a) j ↔ Hit z (U+a) j)

def Equal (s z : State) (T U : Nat) :=
  ∀ a j, H s (T+a) j=H z (U+a) j

def Partition (s z : State) (T U : Nat) :=
  ∀ i j, (run s (T+i)).pos=(run s (T+j)).pos ↔
    (run z (U+i)).pos=(run z (U+j)).pos

variable {s z : State} {T U n : Nat}

theorem window : Strip s z T U n ↔ Short s z T U n := by
  constructor
  · intro h a j hj
    cases j with
    | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | succ j =>
      rw [adjacent,adjacent,row.mp (h a) _ hj,Nat.add_assoc T a,Nat.add_assoc U a,
        row.mp (h (a+1)) j (by omega)]
  intro h a
  apply row.mpr
  intro j hj
  induction j generalizing a with
  | zero => rw [zero,zero]
  | succ j ih =>
    have hh := h a _ hj
    rw [adjacent,adjacent,Nat.add_assoc T a,Nat.add_assoc U a,
      ih (a+1) (by omega)] at hh
    cases ha : down s (T+a) (j+1) <;> cases hb : down z (U+a) (j+1) <;>
      cases hc : down z (U+(a+1)) j <;> simp [ha,hb,hc] at hh ⊢

theorem strips : Equal s z T U ↔ ∀ n, Strip s z T U n :=
  ⟨fun h _ _ _ _ => h _ _,fun h _ j => h j _ _ (Nat.le_refl _)⟩

theorem triangular : Equal s z T U ↔
    ∀ a j, Hit s (T+a) j ↔ Hit z (U+a) j := by
  rw [strips]
  constructor
  · exact fun h a j => window.mp (h (j+1)) a j (by omega)
  exact fun h n => window.mpr fun a j _ => h a j

theorem partition : Equal s z T U ↔ Partition s z T U := by
  rw [triangular]
  constructor
  · intro h i j
    by_cases he : j≤i
    · have hh := h j (i-j)
      rw [Hit,Hit,Delta.Same,Delta.Same,show T+j+(i-j)=T+i by omega,
          show U+j+(i-j)=U+i by omega] at hh
      exact hh
    have hh := h i (j-i)
    rw [Hit,Hit,Delta.Same,Delta.Same,show T+i+(j-i)=T+j by omega,
        show U+i+(j-i)=U+j by omega] at hh
    exact ⟨fun h => (hh.mp h.symm).symm,fun h => (hh.mpr h.symm).symm⟩
  intro h a j
  rw [Hit,Hit,Delta.Same,Delta.Same,Nat.add_assoc,Nat.add_assoc]
  exact h _ _

end LangtonsAnt.SignTrace.Grid
