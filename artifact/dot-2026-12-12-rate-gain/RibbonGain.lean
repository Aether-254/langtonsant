import RibbonGainBlock

/-!
# One-cycle check at a given signal period

Repeat the supplied period 104 times if necessary to synchronize
with the target. The test inspects a finite list of 104 phases.
Its use assumes a signal cycle, not merely repeated sample data.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {s : State} {a b c d : Int} {p U P : Nat}

theorem block_uniform (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P)
    (he : errors s a b c d U p P<marks p P) : Uniform s a b c d := by
  have hh (k : Nat) : k+errors s a b c d U p (P*k)≤marks p (P*k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.mul_succ,marks_add,errors_add,rotate hc hd]
      have hx := whole hd p
      have hy := whole hd (p+P*k)
      omega
  refine ⟨P,hp,fun N => ⟨U,p,P*N,Nat.le_mul_of_pos_left _ hp,?_⟩⟩
  have hx := Nat.mul_le_mul_left P (hh N)
  rwa [Nat.mul_add] at hx

def score (s : State) (a b c d : Int) (U n : Nat) : Bool :=
  (List.range 104).any fun p => decide (26*errors s a b c d U p n<n)

theorem test (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P) :
    score s a b c d U P=true ↔ Below s a b c d := by
  simp only [score,List.any_eq_true,List.mem_range,decide_eq_true_eq,←uniform_iff]
  constructor
  · rintro ⟨p,_,he⟩
    have hm := whole hd p
    exact block_uniform (p:=p) hc hp hd (by omega)
  intro h
  obtain ⟨p,hl,he⟩ := h.block hc hp
  have hm := whole hd p
  exact ⟨p,hl,by omega⟩

theorem test_any (hc : SignalCycle s a b c d U P) (hp : 0<P) :
    score s a b c d U (P*104)=true ↔ Below s a b c d :=
  test (fun _ ht => hc.iterate ht 104) (Nat.mul_pos hp (by decide)) (Nat.dvd_mul_left _ _)

theorem below_iff (hs : InkRectangle s a b c d) :
    Below s a b c d ↔ ∃ U P, 0<P ∧ SignalCycle s a b c d U P ∧
      score s a b c d U (P*104)=true := by
  constructor
  · intro h
    obtain ⟨U,P,hp,hc⟩ := (repeats_iff hs).mpr (h.physical hs).1
    exact ⟨U,P,hp,hc,(test_any hc hp).mpr h⟩
  rintro ⟨U,P,hp,hc,he⟩
  exact (test_any hc hp).mp he

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.block_uniform
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.test
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.test_any
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.below_iff
