import SignReaderRelay

/-!
# Computing changes at lag m+1

The signal compares the observed parity at length m+3 to a sum
of five smaller counts, at lengths m and m+1. Two mixed identities
at the critical length combine with the zero correction one length
later. Thus only the XOR of adjacent return bits remains.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

def mass (low mid : Nat → Nat) (i : Nat) :=
  mid i + mid (i+1) + mid (i+2) + low (i+1) + low (i+2)

def signal (F : Film) (m : Nat) (low mid : Nat → Nat) (i : Nat) :=
  decide (odd (mass low mid i) ≠ F i ((m+1)/4))

def row (s : State) (m i : Nat) := size s i m

theorem equation (s : State) (hr : (m+2)%4=1) (i : Nat) :
    mass (row s m) (row s (m+1)) i =
      size s i (m+3) + 2*(size s (i+1) m + size s (i+2) m) +
      tick (Jump s 0 (m+1) i) + tick (Jump s 0 (m+1) (i+1)) := by
  have ha := mixed s i m
  have hb := mixed s (i+1) m
  have hc := zero_turn s i (by omega : (m+1+2)%4≠1)
  rw [show i+1+1=i+2 by omega] at hb
  rw [show m+1+2=m+3 by omega,show m+1+1=m+2 by omega] at hc
  simp only [mass,row,Jump,Nat.zero_add]
  omega

theorem parity_change {x y t : Nat} {p q : Prop}
    (hx : x=y+2*t+tick p+tick q) :
    (odd x≠odd y) ↔ ¬(p ↔ q) := by
  rw [Ne,odd_iff]
  by_cases hp : p <;> by_cases hq : q <;>
    simp [tick,hp,hq] at hx ⊢ <;> omega

theorem changes (s : State) (hr : (m+2)%4=1) :
    Relays (Jump s 0 (m+1)) (signal (reel s) m (row s m) (row s (m+1))) := by
  intro i
  have hx := parity_change (equation s hr i)
  have hv : signal (reel s) m (row s m) (row s (m+1)) i=true ↔
      ¬(Jump s 0 (m+1) i ↔ Jump s 0 (m+1) (i+1)) := by
    unfold signal reel
    rw [decide_eq_true_eq,show 4*((m+1)/4)+2=m+3 by omega,hx]
  split
  · rename_i he
    have hn := hv.mp he
    by_cases h : Jump s 0 (m+1) i <;> simp [h] at hn ⊢ <;> assumption
  rename_i he
  exact (Classical.byContradiction (fun hn => he (hv.mpr hn)) :
    Jump s 0 (m+1) i ↔ Jump s 0 (m+1) (i+1)).symm

def launch (F : Film) (m : Nat) (low mid : Nat → Nat) (i : Nat) :=
  readRow (m+1) (signal F m low mid) i

theorem launched (s : State) (hr : (m+2)%4=1) (i : Nat) :
    launch (reel s) m (row s m) (row s (m+1)) i=true ↔ Next s i (i+(m+1)) := by
  have hx := row_iff (changes s hr) (permitted s 0 (m+1)) i
  unfold launch
  simpa only [Jump,Nat.zero_add] using hx

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
