import SignTraceTransfer
import QuietMarksTotal

/-!
# Scalar Hamming evolution from the initial coloring

At each finite time, even for an infinite initial coloring, the
board differs at only finitely many sites from time zero. The
sequence of differences of these counts is exactly the ±1
encoding of the corresponding disagreement stream.
-/

namespace LangtonsAnt.SignTrace
open BlackCountBound.Sluice
open BlackCountBound.Sluice.HueMarks (cost)

def increment (s : State) (i : Nat) := (cost s (i+1):Int)-cost s i

def Affine (s : State) (T P : Nat) (d : Int) :=
  ∀ i, T≤i → (cost s (i+P):Int)-cost s i=d

variable {s : State} {a b T P : Nat} {d : Int}

theorem initial (s : State) : signal s.board s=HueDecode.hit s := by
  funext i
  rw [Bool.eq_iff_iff]
  simp only [signal,HueDecode.hit,decide_eq_true_eq,XorArea.support_mem,readColor]
  cases s.board (run s i).pos <;> cases (run s i).board (run s i).pos <;> decide

theorem difference (s : State) (i : Nat) :
    increment s i=turnSign (signal s.board s i) := by
  rw [initial,increment,HueMarks.step_total,turnSign]
  omega

theorem equal :
    increment s a=increment s b ↔ signal s.board s a=signal s.board s b := by
  rw [difference,difference]
  cases signal s.board s a <;> cases signal s.board s b <;> decide

theorem sum (s : State) (a n : Nat) :
    (cost s (a+n):Int)-cost s a=wordGrowthInt n (fun i => signal s.board s (a+i)) := by
  rw [wordGrowthInt_eq_sum_turnSign]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,←difference,increment,←Nat.add_assoc]
    omega

theorem affine_iff :
    (∃ d, Affine s T P d) ↔ Repeats (signal s.board s) T P := by
  constructor
  · rintro ⟨d,h⟩ i hi
    have h0 := h i hi
    have h1 := h (i+1) (by omega)
    rw [show i+1+P=i+P+1 by omega] at h1
    rw [←equal,increment,increment]
    omega
  intro h
  refine ⟨(cost s (T+P):Int)-cost s T,?_⟩
  intro i hi
  induction hi with
  | refl => rfl
  | @step m hm ih =>
    have he := equal.mpr (h m hm)
    unfold increment at he
    rw [show m.succ+P=m+P+1 by omega,Nat.succ_eq_add_one m]
    omega

theorem increments :
    (∀ i, T≤i → increment s (i+P)=increment s i) ↔ Repeats (signal s.board s) T P :=
  forall_congr' fun _ => imp_congr_right fun _ => equal

theorem finite_reference (hf : FiniteSupport s.board) :
    (∃ T d, Affine s T P d) ↔ Eventual (readColor s) P := by
  simp only [affine_iff]
  exact finite hf

theorem finite_increments (hf : FiniteSupport s.board) :
    (∃ T, ∀ i, T≤i → increment s (i+P)=increment s i) ↔ Eventual (readColor s) P := by
  simp only [increments]
  exact finite hf

end LangtonsAnt.SignTrace
