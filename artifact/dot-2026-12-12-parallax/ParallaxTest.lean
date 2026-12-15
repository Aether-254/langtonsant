import ParallaxRates

/-!
# One finite path test at every decidable pair of bounds

After a return, the initial color is read off the first returning
turn. If the path shows none, try white. Above radius three the
upper count bound rules out both a missed black realization and
a false positive from guessing white.
-/
namespace LangtonsAnt.Pigment.Parallax
open Compass Meter Fuse SpanRay
set_option maxHeartbeats 0
variable {R n C : Nat} {s : State} {f : FiniteState}

def seen (n : Nat) (xs : List Point) : Bool :=
  (List.range n).any fun k => decide (0<k ∧ visit xs k=visit xs 0)

def guess (R n : Nat) (xs : List Point) :=
  Pocket.screen R (decode xs n false)

def test (R n : Nat) (xs : List Point) : Bool :=
  if R≤3 ∨ seen n xs=true then blind R n xs else guess R n xs

theorem seen_iff : seen n (steps s n)=true ↔ Back s n := by
  simp only [seen,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨k,a,b,e⟩
    rw [observed (by omega),observed (by omega),run_zero] at e
    exact ⟨k,b,a,e⟩
  rintro ⟨k,a,b,e⟩
  exact ⟨k,b,a,by rw [observed (by omega),observed (by omega),run_zero,e]⟩

theorem guess_white (l : Pocket.budget R≤n) (box : Bounded s R) (w : readColor s 0=false) :
    guess R n (steps s n)=true ↔ Immediate s := by
  rw [guess,←w,complete]
  exact Pocket.identifies Pocket.plan l box

theorem guess_iff (acc : Account) (under : C<critical R)
    (l : Pocket.budget R≤n) (d : f.black.Nodup) (cap : f.black.length≤C)
    (box : Bounded f.toState R) (away : ¬Back f.toState n) :
    guess R n (steps f.toState n)=true ↔ Immediate f.toState := by
  cases e : readColor f.toState 0 with
  | false => exact guess_white l box e
  | true =>
    constructor
    · intro a
      rw [←clean_steps d e away,guess_white l (clean_box box) (clean_white d)] at a
      obtain ⟨i,h⟩ := a
      have z := charge acc l (clean_box box) h (clean_skip d e away)
      have u := charge_upper h
      have y := clean_count e
      omega
    rintro ⟨i,h⟩
    have z := charge acc l box h away
    have u := charge_black h e
    omega

theorem test_iff (acc : Account) (ok : possible R C) (l : Pocket.budget R≤n)
    (d : f.black.Nodup) (cap : f.black.length≤C) (box : Bounded f.toState R) :
    test R n (steps f.toState n)=true ↔ Immediate f.toState := by
  unfold test
  by_cases tiny : R≤3
  · rw [ite_eq_left (Or.inl tiny)]
    exact blind_small short_returns tiny l box
  by_cases a : Back f.toState n
  · rw [ite_eq_left (Or.inr (seen_iff.mpr a)),blind_iff l box,and_iff_left a]
  rw [ite_eq_right (fun h => h.elim tiny (fun y => a (seen_iff.mp y)))]
  exact guess_iff acc (Or.resolve_left ok tiny) l d cap box a

#print axioms seen_iff
#print axioms guess_white
#print axioms guess_iff
#print axioms test_iff
end LangtonsAnt.Pigment.Parallax
