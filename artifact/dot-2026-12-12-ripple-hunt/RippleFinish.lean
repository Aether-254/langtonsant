import RippleDrive

/-!
# Two independently certified sides of a sharp decision length

An upper exclusion uses the guarded paired-budget search. A lower
witness uses the actual observation verifier, not a path inferred
from a successful search. A constant suffix in the test input is not
asserted to be emitted by any ant.
-/
namespace LangtonsAnt.Ripple.Hunt

def Enough (m N : Nat) := ∀ a : State, Light a m →
  stop (signal a) N m=some (key a)

def bit (r i : Nat) : Bool := r.testBit i

def tie (r m n : Nat) :=
  check (bit r) false n &&
  decide (max (bill (guess (bit r) true) n) (bill (guess (bit r) false) n)≤m)

variable {m n N r : Nat}

theorem tie_witness (h : tie r m n=true) :
    ∃ a b : State, Light a m ∧ Light b m ∧ Same (signal a) (signal b) (n+2) ∧
      key a=true ∧ key b=false := by
  have ht := ambiguous (x:=bit r) (n:=n) (m:=m) |>.mpr (by
    simpa [tie] using h)
  obtain ⟨⟨a,ha,hk,he⟩,b,hb,hl,hf⟩ := ht
  exact ⟨a,b,ha,hb,fun i hi => (he i hi).trans (hf i hi).symm,hk,hl⟩

theorem tight (h : seek m m (n+1)=false) (t : tie r m n=true) :
    Enough m N ↔ n+3≤N := by
  constructor
  · intro he
    obtain ⟨a,b,ha,hb,hp,hk,hl⟩ := tie_witness t
    apply Classical.byContradiction
    intro neg
    have eq := (optimal hb N).mp (he b hb) a ha (hp.limit (by omega))
    rw [hk,hl] at eq
    contradiction
  · intro hN a ha
    rw [optimal ha N]
    intro b hb hp
    exact (optimal ha (n+1+2)).mp (cutoff h ha) b hb (hp.limit (by omega))

end LangtonsAnt.Ripple.Hunt
