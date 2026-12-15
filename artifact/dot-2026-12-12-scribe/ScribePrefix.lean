import ScribeCount
import LedgerSpare

/-!
# Cost of a prefix and the remaining prediction budget

Forget every as-yet unseen mark, keeping the original starting pose.
The resulting state realizes the same prefix with precisely as many
marks as the online rule's mistakes. This number is minimum over all
realizations and independent of the initial pose.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {a : Forecast} {s t : State} {m n k C : Nat} {f g : FiniteState}

theorem mono (a : Forecast) (s : State) (l : m≤n) :
    loss a s m≤loss a s n := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    rw [e];exact Nat.le_refl _
  | succ k ih =>
    by_cases e : m=k+1
    · rw [e];exact Nat.le_refl _
    have z := ih (by omega)
    rw [loss]
    omega

theorem Causal.same (causal : Causal a) (x : s.pos=t.pos) (d : s.dir=t.dir)
    (w : Same s t n) : loss a s n=loss a t n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h := shorten w (Nat.le_succ k)
    rw [loss,loss,causal _ _ _ x d h,w k (by omega),ih h]

theorem copied (w : Same s t n) : loss online s n=loss online t n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e := shorten w (Nat.le_succ k)
    have b : online s k=online t k := congrArg guess (tape_eq.mpr e)
    rw [loss,loss,b,w k (by omega),ih e]

def trim (f : FiniteState) (n : Nat) : FiniteState :=
  { f with black := marks f.toState n }

theorem trimmed (f : FiniteState) (n : Nat) :
    Match f (trim f n) n ∧ (trim f n).black.Nodup ∧
      (trim f n).black.length=loss online f.toState n := by
  refine ⟨⟨rfl,rfl,?_⟩,unique _ _,(exact_loss _ _).symm⟩
  apply (cylinder (s:=(trim f n).toState) (t:=f.toState) rfl rfl).mpr
  intro k l
  exact Bool.eq_iff_iff.mpr ((show decide ((run f.toState k).pos∈marks f.toState n)=true ↔
    (run f.toState k).pos∈marks f.toState n from ⟨of_decide_eq_true,decide_eq_true⟩).trans
      (mark_iff.trans (and_iff_right ⟨k,l,rfl⟩)))

theorem realized (f : FiniteState) (n : Nat) :
    (model (tape f.toState n)).black.length=loss online f.toState n := by
  obtain ⟨w,_,_⟩ := least f n
  obtain ⟨a,_,b⟩ := trimmed f n
  have x := upper (model (tape f.toState n)) n
  rw [copied w] at x
  have y := (least (trim f n) n).2.1
  rw [tape_eq.mpr a.reads,b] at y
  omega

theorem lowest (w : Same g.toState f.toState n) : loss online f.toState n≤g.black.length := by
  rw [←copied w]
  exact upper g n

#print axioms Causal.same
#print axioms copied
#print axioms trimmed
#print axioms realized
#print axioms lowest
end LangtonsAnt.Pigment.Scribe
