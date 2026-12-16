import SignTraceDelta

/-!
# Coincidences from adjacent Hamming references

At time a the full board is reset as reference. H(a,k) is the count
after k more moves. Moving the reference one step changes only its
queried site. Two neighboring downward-step indicators, compared at
the SAME absolute query, therefore recover exactly a head return.
-/

namespace LangtonsAnt.SignTrace.Grid
open BlackCountBound.Sluice.HueMarks (cost)
open Delta (Same atSite)

def H (s : State) (a k : Nat) := cost (run s a) k

def down (s : State) (a k : Nat) := decide (H s a (k+1)<H s a k)

def Hit (s : State) (a k : Nat) := Same s a (a+k)

variable {s z : State} {a b j n : Nat}

theorem bit (s : State) (a j : Nat) :
    down s a j=(readColor s (a+j) ^^ atSite s a (a+j)) := by
  have hh := difference (run s a) j
  have hd : down s a j=signal (run s a).board (run s a) j := by
    unfold increment turnSign at hh
    unfold down H
    cases he : signal (run s a).board (run s a) j <;> simp [he] at hh ⊢ <;> omega
  rw [hd,signal,readColor,readColor,atSite,run_add]

theorem zero (s : State) (a : Nat) : down s a 0=false := by
  rw [bit,Nat.add_zero,readColor,atSite]
  simp

theorem adjacent (s : State) (a j : Nat) :
    Hit s a (j+1) ↔ down s a (j+1)≠down s (a+1) j := by
  rw [Hit,←Delta.difference_iff,bit,bit,show a+1+j=a+(j+1) by omega]
  cases readColor s (a+(j+1)) <;> cases atSite s (a+1) (a+(j+1)) <;>
    cases atSite s a (a+(j+1)) <;> decide

theorem update (s : State) (a j : Nat) :
    (H s a (j+1):Int)=(H s a j:Int)+turnSign (down s a j) := by
  have he := difference (run s a) j
  rw [bit,H,H]
  rw [increment] at he
  rw [signal,readColor] at he
  rw [readColor,atSite,run_add]
  omega

theorem row : (∀ j, j≤n → H s a j=H z b j) ↔
    ∀ j, j<n → down s a j=down z b j := by
  constructor
  · intro h j hj
    rw [down,down,h _ hj,h _ (Nat.le_of_lt hj)]
  intro h j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hl := update s a j
    rw [h j (by omega),ih (by omega)] at hl
    have hr := update z b j
    omega

end LangtonsAnt.SignTrace.Grid
