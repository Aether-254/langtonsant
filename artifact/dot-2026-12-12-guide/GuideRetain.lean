import GuideCanonical
import BlankClock

/-!
# One revision per active initial mark on the positive promise

Keep the last positive guess, starting with the exact empty-board
signature. An unconfirmed retained answer incurs a unit of debt
until the next positive scan. This predictor is required to converge
to the right pair only on inputs that have a positive clock.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0
variable {r : Check} {f : FiniteState} {n k : Nat} {a : Pair}

def reserve (q : Nat → Option Pair) : Nat → Pair
  | 0 => (9977,104)
  | n+1 => (q (n+1)).getD (reserve q n)

def retain (r : Check) (xs : List Bool) : Pair :=
  reserve (fun k => observe r (xs.take k)) xs.length

def kept (r : Check) (f : FiniteState) (n : Nat) := retain r (tape f.toState n)

theorem reserve_eq {q w : Nat → Option Pair} (h : ∀ i≤n, q i=w i) :
    reserve q n=reserve w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reserve,reserve,h _ (Nat.le_refl _),ih (fun i l => h i (by omega))]

theorem kept_eq (r : Check) (f : FiniteState) (n : Nat) :
    kept r f n=reserve (view r f) n := by
  unfold kept retain
  rw [show (tape f.toState n).length=n by simp [tape]]
  apply reserve_eq
  intro i l
  simp only [view,tape,←List.map_take,List.take_range,Nat.min_eq_left l]

theorem keep_next (r : Check) (f : FiniteState) (n : Nat) :
    kept r f (n+1)=(view r f (n+1)).getD (kept r f n) := by
  rw [kept_eq,reserve,kept_eq]

theorem empty (f : FiniteState) : (draft f 0).toState=blank := by
  simp [draft,tape,model,collect,FiniteState.toState,blank]

theorem debt (e : Accurate r) (f : FiniteState) (n : Nat) :
    changes (kept r f) n≤errors f n ∧
    (changes (kept r f) n=errors f n → Earliest (draft f n).toState (kept r f n)) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,fun _ => ?_⟩
    rw [empty,kept_eq,reserve]
    exact canonical.mpr ⟨_,Oblique.Clock.first_clock⟩
  | succ n ih =>
    have inc : errors f n≤errors f (n+1) := Scribe.mono _ _ (Nat.le_succ _)
    simp only [changes,keep_next]
    cases q : view r f (n+1) with
    | none =>
      simp only [Option.getD_none,ite_true,Nat.add_zero]
      refine ⟨Nat.le_trans ih.1 inc,?_⟩
      intro a
      rw [stable_cost (Nat.le_succ n) (by omega : errors f (n+1)≤errors f n)]
      exact ih.2 (by omega)
    | some a =>
      have h : Earliest (draft f (n+1)).toState a := by
        rw [observe_eq] at q
        exact ((found (r:=r) e reduced).mp q).1
      simp only [Option.getD_some]
      refine ⟨?_,fun _ => h⟩
      by_cases b : changes (kept r f) n<errors f (n+1)
      · split <;> omega
      rw [stable_cost (Nat.le_succ n) (by omega : errors f (n+1)≤errors f n)] at h
      have eq := unique (ih.2 (by omega)) h
      simp [eq]
      omega

theorem retain_cap (e : Accurate r) (f : FiniteState) (n : Nat) :
    changes (kept r f) n≤f.black.length :=
  Nat.le_trans (debt e f n).1 (capped _ _)

theorem retain_limit (e : Accurate r) (h : Earliest f.toState a) :
    Settles (kept r f) a := by
  obtain ⟨n,u⟩ := positive (r:=r) e reduced h
  refine ⟨n+1,?_⟩
  rintro (_|k) l
  · omega
  rw [keep_next,u _ (by omega)]
  rfl

#print axioms kept_eq
#print axioms debt
#print axioms retain_cap
#print axioms retain_limit
end LangtonsAnt.Pigment.Guide
