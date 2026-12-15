import MeterFuture
import MeterCheck

/-!
# The threshold for accidental agreement with any cyclic phase

At most eleven initial black sites are allowed. If the first 100
reads form a segment of the infinite certified word, the entire
stream agrees in that phase. The 99-read example is not an immediate
cyclic stream in any phase. This is an implication for a match in
*any* phase, not an information-theoretic lower bound for arbitrary
decision procedures.
-/
namespace LangtonsAnt.Pigment.Meter
open Fuse Seal
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {f : FiniteState} {n : Nat}

def Segment (s : State) (n : Nat) : Prop := ∃ i, Window s i n

def Immediate (s : State) : Prop := ∃ i, Signal s i

theorem full (cap : f.black.length≤11) (w : Window f.toState i 100) :
    Signal f.toState i := by
  obtain ⟨lo,h⟩ := boundary i
  have bound := w.lower (by omega)
  have e := (cardinal i).2.2.1.mpr (h (by omega))
  exact w.paid (by omega) (by omega) (by omega)

theorem phase_iff (cap : f.black.length≤11) (l : 100≤n) :
    Window f.toState i n ↔ Signal f.toState i :=
  ⟨fun w => full cap (w.shorten l),fun g k _ => g k⟩

theorem hundred (cap : f.black.length≤11) :
    Segment f.toState 100 ↔ Immediate f.toState :=
  exists_congr fun _ => phase_iff cap (Nat.le_refl _)

theorem exception (a : Window f.toState 78 99) (cap : f.black.length≤11) :
    ¬Immediate f.toState := by
  rintro ⟨j,h⟩
  have e := (a 1 (by decide)).symm.trans (h 1)
  rcases h.rigid cap with ⟨q,_⟩|⟨q,_⟩
  · rw [q] at e
    exact near.2.1 e
  rw [q] at e
  exact near.2.2 e

theorem synth (i : Fin 104) (n : Nat) (h : n≤116) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=cost i n ∧ Window f.toState i n :=
  ⟨inc i n,fee_nodup i n,rfl,incurs h⟩

theorem ninety_nine :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=11 ∧
      Window f.toState 78 99 ∧ ¬Immediate f.toState := by
  obtain ⟨g,d,l,w⟩ := synth 78 99 (by decide)
  have e := l.trans near.1
  exact ⟨g,d,e,w,exception w (Nat.le_of_eq e)⟩

theorem exact_threshold :
    (∀ f : FiniteState, f.black.length≤11 → Segment f.toState n → Immediate f.toState)
      ↔ 100≤n := by
  constructor
  · intro h
    by_cases e : 100≤n
    · exact e
    obtain ⟨g,_,a,w,b⟩ := ninety_nine
    exact (b (h g (by omega) ⟨78,w.shorten (by omega)⟩)).elim
  rintro le g c ⟨i,w⟩
  exact ⟨i,full c (w.shorten le)⟩

theorem finite_threshold {cap : Nat} :
    (∃ n, ∀ f : FiniteState, f.black.length≤cap → Segment f.toState n → Immediate f.toState)
      ↔ cap≤11 := by
  constructor
  · rintro ⟨k,h⟩
    by_cases e : cap≤11
    · exact e
    obtain ⟨f,_,a,w,b⟩ := twelve k
    obtain ⟨_,q⟩ := h f (by omega) ⟨12,w⟩
    exact (b q.periodic).elim
  intro e
  exact ⟨100,fun f l => (hundred (Nat.le_trans l e)).mp⟩

#print axioms full
#print axioms phase_iff
#print axioms hundred
#print axioms exception
#print axioms ninety_nine
#print axioms exact_threshold
#print axioms finite_threshold
end LangtonsAnt.Pigment.Meter
