import SignTraceOnset
import SignCheckBlank

/-!
# Bounded streaming maxima

The state changes once per index. An index used as a mark is
always stored plus one; thus 0 denotes the absence of a mark.
-/

namespace LangtonsAnt.SignTrace.Signature

variable {α : Type}

def sweep (step : α → α) (score : Nat → α → Nat) : α → Nat → Nat → Nat → Nat
  | _,_,0,z => z
  | g,i,n+1,z => sweep step score (step g) (i+1) n (max z (score i g))

theorem sweep_le {step : α → α} {traj : Nat → α}
    (h : ∀ i, step (traj i)=traj (i+1)) (score : Nat → α → Nat) (a n z B : Nat) :
    sweep step score (traj a) a n z≤B ↔
      z≤B ∧ ∀ i, a≤i → i<a+n → score i (traj i)≤B := by
  induction n generalizing a z with
  | zero =>
    rw [sweep]
    exact ⟨fun hz => ⟨hz,fun _ _ _ => by omega⟩,fun hh => hh.1⟩
  | succ n ih =>
    rw [sweep,h,ih,Nat.max_le]
    constructor
    · rintro ⟨⟨hz,ha⟩,hh⟩
      refine ⟨hz,?_⟩
      intro i hi hj
      by_cases hia : i=a
      · exact hia.symm ▸ ha
      exact hh i (by omega) (by omega)
    rintro ⟨hz,hh⟩
    exact ⟨⟨hz,hh a (by omega) (by omega)⟩,fun i hi hj => hh i (by omega) (by omega)⟩

def highest (xs : List α) (m : α → Nat) : Nat :=
  xs.foldr (fun x z => max (m x) z) 0

theorem highest_le (xs : List α) (m : α → Nat) (B : Nat) :
    highest xs m≤B ↔ ∀ x∈xs, m x≤B := by
  induction xs with
  | nil => simp [highest]
  | cons x xs ih =>
    change max (m x) (highest xs m)≤B ↔ _
    rw [Nat.max_le,ih]
    simp

theorem next (f : FiniteState) (i : Nat) : (f.run i).step=f.run (i+1) := rfl

def tagged (X : List Point) (i : Nat) (g : FiniteState) : Nat :=
  if g.pos∈X then i+1 else 0

def early (f : FiniteState) (U : Nat) : Nat :=
  sweep FiniteState.step (tagged f.black) f 0 U 0

theorem early_le (f : FiniteState) (U B : Nat) :
    early f U≤B ↔ ∀ i, i<U → (f.run i).pos∈f.black → i<B := by
  unfold early
  have h := sweep_le (next f) (tagged f.black) 0 U 0 B
  simp only [Nat.zero_add,Nat.zero_le,true_and,forall_const,tagged] at h
  exact h.trans (by
    constructor
    · intro hh i hi hm
      have he := hh i hi
      rw [ite_eq_left hm] at he
      omega
    intro hh i hi
    split
    · exact hh i hi (by assumption)
    exact Nat.zero_le _)

end LangtonsAnt.SignTrace.Signature
