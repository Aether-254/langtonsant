import ScribeRead

/-!
# Exact mistake count at every prefix

Causality permits the predictor to depend on the starting pose, all
past movements and all past read bits. A disclosed total count can
be fixed as an external parameter of the predictor. The online rule
below needs neither pose nor count.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {s t : State} {k n m : Nat} {p : Point} {f : FiniteState}

abbrev Forecast := State → Nat → Bool

def Causal (a : Forecast) := ∀ s t : State, ∀ k, s.pos=t.pos → s.dir=t.dir →
  Same s t k → a s k=a t k

def online (s : State) (k : Nat) := guess (tape s k)

theorem online_causal : Causal online := by
  intro s t k _ _ w
  exact congrArg guess (tape_eq.mpr w)

def loss (a : Forecast) (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => loss a s k + if a s k=readColor s k then 0 else 1

def marks (s : State) : Nat → List Point
  | 0 => []
  | k+1 => if online s k=readColor s k then marks s k else (run s k).pos::marks s k

theorem exact_loss (s : State) (n : Nat) : loss online s n=(marks s n).length := by
  induction n with
  | zero => rfl
  | succ k ih => rw [loss,marks,ih];split <;> rfl

theorem hit_iff : online s n≠readColor s n ↔ Hit s n := error _ _

theorem query_succ : Query s (n+1) p ↔ Query s n p ∨ (run s n).pos=p := by
  constructor
  · rintro ⟨j,u,e⟩
    by_cases a : j=n
    · subst j;exact Or.inr e
    exact Or.inl ⟨j,by omega,e⟩
  rintro (⟨j,u,e⟩|e)
  · exact ⟨j,by omega,e⟩
  exact ⟨n,by omega,e⟩

theorem mark_iff : p∈marks s n ↔ Query s n p ∧ s.board p=true := by
  induction n with
  | zero => simp [marks,Query]
  | succ k ih =>
    rw [marks,query_succ]
    split
    · rename_i e
      rw [ih]
      constructor
      · exact fun ⟨a,b⟩ => ⟨Or.inl a,b⟩
      rintro ⟨a|a,b⟩
      · exact ⟨a,b⟩
      subst p
      exact ⟨Classical.byContradiction (fun u => hit_iff.mpr ⟨first_iff.mpr u,b⟩ e),b⟩
    rename_i miss
    have c := (hit_iff.mp miss).2
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨a,b⟩)
      · exact ⟨Or.inr rfl,c⟩
      exact ⟨Or.inl a,b⟩
    rintro ⟨a|a,b⟩
    · exact Or.inr ⟨a,b⟩
    exact Or.inl a.symm

theorem unique (s : State) (n : Nat) : (marks s n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [marks]
    split
    · exact ih
    rename_i miss
    have fresh := first_iff.mp (hit_iff.mp miss).1
    exact List.nodup_cons.mpr ⟨fun m => fresh (mark_iff.mp m).1,ih⟩

theorem upper (f : FiniteState) (n : Nat) : loss online f.toState n ≤ f.black.length := by
  rw [exact_loss]
  exact (unique _ _).length_le_of_subset (fun _ m => of_decide_eq_true (mark_iff.mp m).2)

#print axioms online_causal
#print axioms exact_loss
#print axioms mark_iff
#print axioms upper
end LangtonsAnt.Pigment.Scribe
