import FrayVerdict

/-!
# No context-free dictionary for any unbounded mark budget

No monotonicity, growth rate or restriction on the gaps between
the large values is assumed. For each visible length the extension
horizon is chosen once, before the word itself.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Ledger
set_option maxHeartbeats 700000
variable {α : Type} {g : Grammar α} {C : Nat → Nat} {w : List Bool}
  {M : Nat} {f : FiniteState}

def Unbounded (C : Nat → Nat) := ∀ k, ∃ M, k≤C M

def Supply (C : Nat → Nat) (w : List Bool) :=
  w∈Gloss.dictionary w.length (C w.length)

def AtMost (C : Nat → Nat) (w : List Bool) :=
  ∃ f : FiniteState, f.black.length≤C w.length ∧ tape f.toState w.length=w

def Exact (C : Nat → Nat) (w : List Bool) :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C w.length ∧
    frame f ∧ tape f.toState w.length=w

theorem at_most : Supply C w ↔ AtMost C w := Gloss.at_most

theorem exact_iff : Supply C w ↔ Exact C w := by
  unfold Supply Exact
  rw [Gloss.exact_count]
  simp only [frame,and_assoc]

theorem spike (h : Unbounded C) (N d : Nat) : ∃ M≥N, d≤C M := by
  induction N generalizing d with
  | zero =>
    obtain ⟨M,k⟩ := h d
    exact ⟨M,Nat.zero_le _,k⟩
  | succ N ih =>
    obtain ⟨M,a,b⟩ := ih (d+C N+1)
    have z : M≠N := by intro v;subst M;omega
    exact ⟨M,by omega,by omega⟩

theorem common (h : Unbounded C) (N : Nat) :
    ∃ M≥N, N≤C M ∧ ∀ w : List Bool, w.length=N → Calyx.Real w →
      ∃ f, Padded w M (C M) f := by
  obtain ⟨M,a,b⟩ := spike h N N
  refine ⟨M,a,b,?_⟩
  intro w e t
  obtain ⟨u,v⟩ := Gloss.sound t
  exact pad (Gloss.at_most.mpr ⟨model w,by omega,u⟩) (by omega)

theorem exact_horizon (p : Padded w M (C M) f) :
    Exact C (tape f.toState M) := by
  unfold Exact
  rw [show (tape f.toState M).length=M by simp [tape]]
  exact ⟨f,p.nodup,p.price,p.origin,rfl⟩

theorem common_prefix (h : Unbounded C) (N : Nat) :
    ∃ M≥N, ∀ w : List Bool, w.length=N → Calyx.Real w →
      ∃ z, (w++z).length=M ∧ Exact C (w++z) := by
  obtain ⟨M,a,_,t⟩ := common h N
  refine ⟨M,a,?_⟩
  intro w l b
  obtain ⟨f,p⟩ := t w l b
  obtain ⟨z,e⟩ := p.extends_word
  exact ⟨z,by rw [←e];simp [tape],e ▸ exact_horizon p⟩

theorem not_contained (h : Unbounded C) (ok : Sound g.spells) (D : Nat) :
    ∃ w : List Bool, D≤w.length ∧ Supply C w ∧ ¬g.spells w := by
  obtain ⟨w,_,t,u⟩ := missing ok
  obtain ⟨M,a,b⟩ := spike h (D+w.length) w.length
  obtain ⟨f,p⟩ := pad (within t (show w.length≤2*C M by omega)) (show w.length≤M by omega)
  exact ⟨tape f.toState M,by simp [tape];omega,exact_iff.mpr (exact_horizon p),rejected u p⟩

theorem no_supply (h : Unbounded C) : ¬ContextFree (Supply C) := by
  rintro ⟨α,g,p⟩
  have ok : Sound g.spells := fun w t => member ((p w).mp t)
  obtain ⟨w,_,u,v⟩ := not_contained h ok 0
  exact v ((p w).mpr u)

theorem no_exact (h : Unbounded C) : ¬ContextFree (Exact C) := by
  rintro ⟨α,g,p⟩
  exact no_supply h ⟨α,g,fun w => (p w).trans exact_iff.symm⟩

theorem no_at_most (h : Unbounded C) : ¬ContextFree (AtMost C) := by
  rintro ⟨α,g,p⟩
  exact no_supply h ⟨α,g,fun w => (p w).trans at_most.symm⟩

#print axioms at_most
#print axioms exact_iff
#print axioms spike
#print axioms common
#print axioms exact_horizon
#print axioms common_prefix
#print axioms not_contained
#print axioms no_supply
#print axioms no_exact
#print axioms no_at_most
end LangtonsAnt.Pigment.Wicker.Fray
