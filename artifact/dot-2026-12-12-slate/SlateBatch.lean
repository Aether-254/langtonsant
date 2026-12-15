import SlateUnique

/-!
# Finite tests of disjoint active-read layers

A test is bounded entry search on a recovered explicit input.
Fuel in a group is a common existential witness, not a promised
decision deadline.
-/
namespace LangtonsAnt.Pigment.Slate
open Strata Ledger
set_option maxHeartbeats 0
variable {n d k m : Nat} {xs : List Bool}

def test (fuel : Nat) (xs : List Bool) : Bool :=
  (searchEntry fuel (model xs)).isSome

def batch (n d fuel : Nat) : Bool := (layer n d).all (test fuel)

theorem test_iff : test k xs=true ↔ ∃ i≤k, checkEntry ((model xs).run i)=true := by
  unfold test
  constructor
  · intro h
    cases p : searchEntry k (model xs) with
    | none => simp [p] at h
    | some i => exact ⟨i,searchEntry_sound p⟩
  rintro ⟨i,u,g⟩
  obtain ⟨j,e⟩ := searchEntry_complete u g
  rw [e]
  rfl

theorem ever : (∃ k, test k xs=true) ↔ Standard (trace (model xs)) := by
  change _ ↔ Standard (readColor (model xs).toState)
  rw [standard_trace,eventuallyStandard_iff_checkEntry]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨i,_,e⟩ := test_iff.mp h
    exact ⟨i,e⟩
  rintro ⟨i,h⟩
  exact ⟨i,test_iff.mpr ⟨i,Nat.le_refl _,h⟩⟩

theorem later (l : k≤m) (h : test k xs=true) : test m xs=true := by
  obtain ⟨i,b,g⟩ := test_iff.mp h
  exact test_iff.mpr ⟨i,Nat.le_trans b l,g⟩

theorem uniform {α : Type} (p : Nat → α → Bool)
    (grow : ∀ k m x, k≤m → p k x=true → p m x=true)
    (ls : List α) : (∃ k, ls.all (p k)=true) ↔ ∀ x∈ls, ∃ k, p k x=true := by
  constructor
  · rintro ⟨k,g⟩ x a
    exact ⟨k,List.all_eq_true.mp g x a⟩
  induction ls with
  | nil => exact fun _ => ⟨0,rfl⟩
  | cons x ls ih =>
    intro h
    obtain ⟨a,u⟩ := h x (List.mem_cons_self ..)
    obtain ⟨b,v⟩ := ih (fun y e => h y (List.mem_cons_of_mem _ e))
    refine ⟨a+b,List.all_eq_true.mpr ?_⟩
    intro y e
    rcases List.mem_cons.mp e with rfl|e
    · exact grow a _ _ (by omega) u
    exact grow b _ _ (by omega) (List.all_eq_true.mp v _ e)

theorem batch_iff :
    (∃ fuel, batch n d fuel=true) ↔ ∀ x, Last x n d → Standard x := by
  unfold batch
  rw [uniform test (fun _ _ _ h => later h)]
  constructor
  · intro h x g
    obtain ⟨xs,u,rfl⟩ := codes.mp g
    exact ever.mp (h xs u)
  intro h xs a
  exact ever.mpr (h _ (sound a).1)

#print axioms test_iff
#print axioms ever
#print axioms later
#print axioms uniform
#print axioms batch_iff
end LangtonsAnt.Pigment.Slate
