import LedgerSpare

/-!
# Exact pointwise stopping rule

Safe sees a read prefix and an upper bound C. Equipped additionally
receives the initial pose, hence also the entire pose history through
move n. Detailed also knows the exact count. The same criterion works
for all three, with the *effective* cap (exact count if disclosed).
The theorem is about a concrete prefix and all its realizations,
not a worst-case observation budget.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {n C : Nat} {Q : State → Prop}

def Safe (Q : State → Prop) (f : FiniteState) (C n : Nat) :=
  ∀ g : FiniteState, g.black.Nodup → g.black.length≤C → Same g.toState f.toState n → Q g.toState

def Equipped (Q : State → Prop) (f : FiniteState) (C n : Nat) :=
  ∀ g : FiniteState, g.black.Nodup → g.black.length≤C → Match f g n → Q g.toState

def Detailed (Q : State → Prop) (f : FiniteState) (n : Nat) :=
  ∀ g : FiniteState, g.black.Nodup → g.black.length=f.black.length → Match f g n → Q g.toState

theorem replace (pin : Pinned Q) (d : f.black.Nodup) (a : ¬Covered f n) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=f.black.length ∧
      Match f g n ∧ ¬Q g.toState := by
  obtain ⟨p,m,_,h,e,u,w⟩ := erase d a
  obtain ⟨_,_,g,t,b,x,_,neg⟩ := insert pin u n
  have l := List.length_pos_of_mem m
  refine ⟨g,b,?_,w.trans x,neg⟩
  rw [t,List.length_cons,e,List.length_erase_of_mem m];omega

theorem Detailed.cover (h : Detailed Q f n) (pin : Pinned Q) (d : f.black.Nodup) :
    Q f.toState ∧ Covered f n := by
  refine ⟨h f d rfl ⟨rfl,rfl,fun _ _ => rfl⟩,?_⟩
  apply Classical.byContradiction
  intro a
  obtain ⟨g,b,l,m,neg⟩ := replace pin d a
  exact neg (h g b l m)

theorem detailed (pin : Pinned Q) (d : f.black.Nodup) :
    Detailed Q f n ↔ Q f.toState ∧ Covered f n := by
  constructor
  · exact fun h => h.cover pin d
  rintro ⟨p,c⟩ g _ e w
  rw [c.fixed d (Nat.le_of_eq e) w.pos w.dir w.reads]
  exact p

theorem equipped (pin : Pinned Q) (d : f.black.Nodup) (a : f.black.length≤C) :
    Equipped Q f C n ↔ Q f.toState ∧ Exhausted f C n := by
  constructor
  · intro h
    have w : Detailed Q f n := fun g b e => h g b (by omega)
    obtain ⟨p,c⟩ := w.cover pin d
    refine ⟨p,?_,c⟩
    by_cases full : f.black.length=C
    · exact full
    obtain ⟨_,_,g,t,b,x,_,neg⟩ := insert pin d n
    exact (neg (h g b (by rw [t,List.length_cons];omega) x)).elim
  rintro ⟨p,e,c⟩ g _ l w
  rw [c.fixed d (by omega) w.pos w.dir w.reads]
  exact p

theorem safe (pin : Pinned Q) (inv : Invariant Q)
    (d : f.black.Nodup) (a : f.black.length≤C) :
    Safe Q f C n ↔ Q f.toState ∧ Exhausted f C n := by
  constructor
  · intro h
    exact (equipped pin d a).mp (fun g b l w => h g b l w.reads)
  rintro ⟨p,e,c⟩ g _ l w
  exact inv (c.forecast d (by omega) w).symm p

theorem exact_count (pin : Pinned Q) (inv : Invariant Q) (d : f.black.Nodup) :
    (∀ g : FiniteState, g.black.Nodup → g.black.length=f.black.length →
      Same g.toState f.toState n → Q g.toState) ↔ Q f.toState ∧ Covered f n := by
  constructor
  · intro h
    exact (detailed pin d).mp (fun g b l w => h g b l w.reads)
  rintro ⟨p,c⟩ g _ l w
  exact inv (c.forecast d (Nat.le_of_eq l) w).symm p

#print axioms replace
#print axioms detailed
#print axioms equipped
#print axioms safe
#print axioms exact_count
end LangtonsAnt.Pigment.Ledger
