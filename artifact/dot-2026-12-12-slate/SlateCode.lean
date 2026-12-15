import StrataDensity
import TilesChoose

/-!
# Canonical code for the last active read

Exception flags are stored in reverse order. The first flag in each
layer is true, coding a new initial black site at the last index.
Previous flags are enumerated at exact weight. Filtering out illegal
words is a check on the reconstructed input, not a conjectural test.
-/
namespace LangtonsAnt.Pigment.Slate
open Strata Ledger Scribe
set_option maxHeartbeats 0
variable {n d : Nat} {s : State} {xs ys : List Bool}

def emit : List Bool → List Bool
  | [] => []
  | b::bs => Gloss.grow guess b (emit bs)

def code (s : State) : Nat → List Bool
  | 0 => []
  | n+1 => decide (online s n≠readColor s n)::code s n

theorem width (xs : List Bool) : (emit xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [emit,Gloss.grow,ih]

theorem inject (h : emit xs=emit ys) : xs=ys := by
  have b : xs.length=ys.length := by simpa only [width] using congrArg List.length h
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp b.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at b
    | cons y ys =>
      obtain ⟨e,rfl⟩ := Gloss.inject (by rw [emit,emit] at h;exact h :
          Gloss.grow guess x (emit xs)=Gloss.grow guess y (emit ys))
      rw [ih e (by simpa using b)]

theorem replay (s : State) (n : Nat) : emit (code s n)=tape s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code,emit,Gloss.grow,ih,Gloss.tape_succ,online]
    cases guess (tape s n) <;> cases readColor s n <;> simp

theorem spent (s : State) (n : Nat) : (code s n).count true=loss online s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code,loss]
    by_cases e : online s n=readColor s n <;> simp [e,ih]

theorem extent (s : State) (n : Nat) : (code s n).length=n := by
  rw [←width,replay]
  simp [tape]

def layer (n d : Nat) :=
  ((Tiles.fixed n d).map (fun xs => emit (true::xs))).filter Gloss.legal

theorem unique (n d : Nat) : (layer n d).Nodup := by
  suffices t : ((Tiles.fixed n d).map (fun p => emit (true::p))).Nodup from t.filter _
  apply (Tiles.free n d).map
  intro xs ys b h
  exact b (List.cons.inj (inject h)).2

theorem work (n d : Nat) : (layer n d).length≤Tiles.choose n d := by
  rw [←Tiles.choose_count]
  apply Nat.le_trans (List.length_filter_le _ _)
  simp

theorem member (h : xs∈layer n d) :
    ∃ p, p.length=n ∧ p.count true=d ∧ emit (true::p)=xs ∧ Gloss.legal xs=true := by
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  obtain ⟨p,w,e⟩ := List.mem_map.mp u
  exact ⟨p,(Tiles.occurs.mp w).1,(Tiles.occurs.mp w).2,e,v⟩

#print axioms inject
#print axioms replay
#print axioms spent
#print axioms unique
#print axioms work
end LangtonsAnt.Pigment.Slate
