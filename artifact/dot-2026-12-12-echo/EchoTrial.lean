import EchoBudget

/-!
# Exact compatibility with a fixed translating clock

After at least T+P bits are known, a compatible positive stream can
be recovered by extending the observed clock, reconstructing the
marks before its geometric deadline, and checking the resulting state.
The actual supplied tape is rechecked in full, including any bits
beyond the reconstruction budget. No realizability promise is needed.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {T P C n : Nat} {xs : List Bool} {Q : State → Prop}

def Possible (Q : State → Prop) (C : Nat) (xs : List Bool) :=
  ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤C ∧
    tape g.toState xs.length=xs ∧ Q g.toState

def accept (test : FiniteState → Bool) (C : Nat) (xs : List Bool) (g : FiniteState) :=
  decide (g.black.length≤C) && test g && (tape g.toState xs.length == xs)

def trial (test : FiniteState → Bool) (T P C : Nat) (xs : List Bool) :=
  accept test C xs (model (expand T P (deadline T P xs) xs))

theorem accept_iff {test : FiniteState → Bool} (ok : ∀ g, test g=true ↔ Q g.toState)
    {g : FiniteState} :
    accept test C xs g=true ↔ g.black.length≤C ∧ tape g.toState xs.length=xs ∧ Q g.toState := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,ok]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem trial_iff {test : FiniteState → Bool} (p : 0<P)
    (ok : ∀ g, test g=true ↔ Clock T P g.toState) (l : T+P≤xs.length) :
    trial test T P C xs=true ↔ Possible (Clock T P) C xs := by
  rw [trial,accept_iff ok]
  constructor
  · exact fun h => ⟨_,distinct _,h⟩
  rintro ⟨g,_,u,e,c⟩
  have x := expand_eq p c l (deadline T P xs)
  rw [e] at x
  rw [x]
  obtain ⟨_,a,_⟩ := least g (deadline T P xs)
  have b := recover p c l
  rw [e] at b
  exact ⟨Nat.le_trans a u,(tape_eq.mpr (fun k _ => b k)).trans e,Clock.invariant _ _ b.symm c⟩

theorem tape_take (s : State) (l : n≤C) : (tape s C).take n=tape s n := by
  induction n generalizing s C with
  | zero => simp [tape]
  | succ k ih =>
    cases C with
    | zero => omega
    | succ m => rw [tape_step,tape_step,List.take_succ_cons,ih _ (by omega)]

theorem extension (Q : State → Prop) (C : Nat) (xs : List Bool) (n : Nat) :
    (∃ ys : List Bool, ys.length=n ∧ Possible Q C (xs++ys)) ↔ Possible Q C xs := by
  constructor
  · rintro ⟨ys,_,f,d,u,e,h⟩
    refine ⟨f,d,u,?_,h⟩
    rw [←tape_take f.toState (C:=(xs++ys).length) (by simp),e,List.take_left]
  rintro ⟨f,d,u,e,h⟩
  let ys := (tape f.toState (xs.length+n)).drop xs.length
  have a : ys.length=n := by simp [ys,tape]
  refine ⟨ys,a,f,d,u,?_,h⟩
  rw [List.length_append,a]
  have b := List.take_append_drop xs.length (tape f.toState (xs.length+n))
  rw [tape_take _ (by omega),e] at b
  exact b.symm

#print axioms trial_iff
#print axioms extension
end LangtonsAnt.Pigment.Echo
