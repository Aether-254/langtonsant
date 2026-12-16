import SignCheckGeometry

/-!
# Streaming the scalar prefix condition

Use finite-list ant states directly. The initial step balance
uses P queries, then a shifted pair of states is advanced in
lockstep, comparing their time-zero disagreement bits.
-/

namespace LangtonsAnt.SignTrace.AffineCheck
open BlackCountBound.Sluice.HueMarks (cost)

def bit (X : List Point) (g : FiniteState) :=
  decide (g.pos∈g.black) ^^ decide (g.pos∈X)

def march (X : List Point) : FiniteState → Nat → Int → Int
  | _,0,z => z
  | g,n+1,z => march X g.step n (z+turnSign (bit X g))

def scan (X : List Point) : FiniteState → FiniteState → Nat → Bool
  | _,_,0 => true
  | g,h,n+1 => if bit X g=bit X h then scan X g.step h.step n else false

def lag (s : State) (P i : Nat) := (cost s (i+P):Int)-cost s i

theorem measured (f : FiniteState) (a : Nat) :
    bit f.black (f.run a)=signal f.toState.board f.toState a := by
  rw [signal,readColor,←FiniteState.toState_run]
  rfl

theorem balance (f : FiniteState) (a n : Nat) (z : Int) :
    march f.black (f.run a) n z=z+lag f.toState n a := by
  induction n generalizing a z with
  | zero => simp [march,lag]
  | succ n ih =>
    rw [march,measured,←FiniteState.run,Nat.succ_eq_add_one a,ih,←difference]
    unfold lag increment
    rw [show a+1+n=a+(n+1) by omega]
    omega

theorem compare_bits (f : FiniteState) (a P n : Nat) :
    scan f.black (f.run a) (f.run (a+P)) n=true ↔
      ∀ j, j<n → increment f.toState (a+j+P)=increment f.toState (a+j) := by
  induction n generalizing a with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,measured,measured,←FiniteState.run,←FiniteState.run,
      Nat.succ_eq_add_one a,Nat.succ_eq_add_one (a+P),show a+P+1=a+1+P by omega]
    split
    · rename_i hh
      rw [ih]
      constructor
      · intro hs j hj
        cases j with
        | zero => exact equal.mpr hh.symm
        | succ j =>
          rw [show a+j.succ=a+1+j by omega]
          exact hs _ (by omega)
      intro hs j hj
      rw [show a+1+j=a+j.succ by omega]
      exact hs _ (by omega)
    rename_i hh
    exact ⟨by intro h;contradiction,fun h => (hh (equal.mp (h 0 (by omega))).symm).elim⟩

theorem step (s : State) (P i : Nat) :
    lag s P (i+1)=lag s P i ↔ increment s (i+P)=increment s i := by
  unfold lag increment
  rw [show i+1+P=i+P+1 by omega]
  omega

end LangtonsAnt.SignTrace.AffineCheck
