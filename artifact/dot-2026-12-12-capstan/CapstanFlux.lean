import PlimsollCompass

/-!
# Outward flux on one side

A is the last free column, not the first charged one.
A rightward step is charged precisely when it ends east
of A. No step crossing back is charged.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def press (V W U : Int) : Nat := if V<W ∧ U<W then 1 else 0

def tick (s : State) (U : Int) (n : Nat) := press (x s n) (x s (n+1)) U

def flux (s : State) (U : Int) : Nat → Nat
  | 0 => 0
  | n+1 => flux s U n + tick s U n

def Rate (b d : Nat) : Prop :=
  ∀ (s : State), (∀ p : Point, s.pos.1<p.1 → s.board p=false) →
    ∀ N : Nat, b*(x s N-s.pos.1).toNat ≤ flux s s.pos.1 N + d

theorem add (s : State) (U : Int) (i j : Nat) :
    flux s U (i+j) = flux s U i + flux (run s i) U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,flux,ih,flux,←Nat.add_assoc]
    simp only [tick,x,←run_add,Nat.add_assoc]

theorem longer (s : State) (U : Int) (m : i≤j) :
    flux s U i≤flux s U j := by
  obtain ⟨n,rfl⟩ := Nat.le.dest m
  rw [add];omega

theorem wider (s : State) (N : Nat) (m : U≤V) :
    flux s V N≤flux s U N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [flux,flux]
    apply Nat.add_le_add ih
    unfold tick press;split <;> split <;> omega

theorem clipped (h : Below Prod.fst s N) (m : i≤N) (U : Int) :
    flux (shadow s) U i=flux s U i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [flux,flux,ih (by omega)]
    simp only [tick,x,(copy h m).1,(copy (i:=i) h (by omega)).1]

theorem Rate.clean (u : Rate b d) (h : Below Prod.fst s N) :
    b*(x s N-s.pos.1).toNat ≤ flux s s.pos.1 N + d := by
  have v := u (shadow s) (fun p m => by change s.pos.1<_ at m; simp [shadow,show ¬p.1≤s.pos.1 by omega]) N
  rw [clipped h (Nat.le_refl N),x,(copy h (Nat.le_refl N)).1] at v
  exact v

#print axioms add
#print axioms longer
#print axioms wider
#print axioms clipped
#print axioms Rate.clean
end LangtonsAnt.Foreland.Capstan
