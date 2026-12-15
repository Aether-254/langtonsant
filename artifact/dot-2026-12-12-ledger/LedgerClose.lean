import LedgerChoice
import LedgerActive

/-!
# The last possible affirmative stopping time

The exact first affirmative time of a positive instance is the first
n by which all initially black points have been queried. If any such
n exists it is no later than T+J(P−L). The deadline is an upper
bound; it is not claimed optimal as a function of P and L.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {T P C B n : Nat} {v : Point}

def AllUsed (f : FiniteState) : Prop :=
  ∀ p∈f.black, ∃ k, (run f.toState k).pos=p

theorem Covered.all (h : Covered f n) : AllUsed f := by
  intro p m
  obtain ⟨k,_,e⟩ := h p m
  exact ⟨k,e⟩

theorem AllUsed.close (a : AllUsed f) (h : HighwayFrom f.toState T P v) (p : 0<P) :
    Covered f (T+cutoff P (stride v)) := by
  intro x m
  exact active h p f.finiteSupport (decide_eq_true m) (a x m)

theorem AllUsed.by_bound (a : AllUsed f) (h : By T B f.toState) :
    Covered f (T+B*B) := by
  obtain ⟨P,p,u,v,c⟩ := h
  have z := cutoff_le P (stride v) (stride_bounds (advance c) p).1
  exact (a.close c p).mono (Nat.add_le_add_left (Nat.le_trans z (Nat.mul_le_mul u u)) T)

theorem when_clock (d : f.black.Nodup) (h : HighwayFrom f.toState T P v) (p : 0<P) :
    ((∃ n, Detailed (Clock T P) f n) ↔ AllUsed f) ∧
    (Detailed (Clock T P) f (T+cutoff P (stride v)) ↔ AllUsed f) := by
  have spec (n : Nat) : Detailed (Clock T P) f n ↔ Covered f n :=
    (detailed (Separates.pinned (Clock.separates p)) d).trans (and_iff_right ⟨v,h⟩)
  exact ⟨⟨fun ⟨n,m⟩ => ((spec n).mp m).all,fun a => ⟨_,(spec _).mpr (a.close h p)⟩⟩,
    ⟨fun m => ((spec _).mp m).all,fun a => (spec _).mpr (a.close h p)⟩⟩

theorem when_family (d : f.black.Nodup) (u : f.black.length≤C) :
    ((∃ n, Safe (By T B) f C n) ↔ By T B f.toState ∧ f.black.length=C ∧ AllUsed f) ∧
    (Safe (By T B) f C (T+B*B) ↔ By T B f.toState ∧ f.black.length=C ∧ AllUsed f) := by
  have down (n : Nat) (m : Safe (By T B) f C n) :
      By T B f.toState ∧ f.black.length=C ∧ AllUsed f := by
    obtain ⟨h,e,c⟩ := (family d u).1.mp m
    exact ⟨h,e,c.all⟩
  have up (m : By T B f.toState ∧ f.black.length=C ∧ AllUsed f) :
      Safe (By T B) f C (T+B*B) :=
    (family d u).1.mpr ⟨m.1,m.2.1,m.2.2.by_bound m.1⟩
  exact ⟨⟨fun ⟨n,a⟩ => down n a,fun a => ⟨_,up a⟩⟩,⟨down _,up⟩⟩

#print axioms AllUsed.close
#print axioms AllUsed.by_bound
#print axioms when_clock
#print axioms when_family
end LangtonsAnt.Pigment.Ledger
