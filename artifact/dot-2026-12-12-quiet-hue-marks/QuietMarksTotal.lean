import QuietMarksParity

/-!
# From one endpoint total to the entire Hamming trace

Only the selected endpoint's scalar distance is needed, not its
four phase counts. The signs reconstructed from the tape and mask
are integrated from either side using signed arithmetic.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open XorArea (support)
open HueDecode (hit)

def cost (s : State) (i : Nat) := (support s i).length

def delta (f : Nat → Bool) : Nat → Int
  | 0 => 0
  | j+1 => delta f j + if f j then -1 else 1

def read (right : Bool) (H : Nat) (w u : Word) (i : Nat) :=
  let f := negative right w u
  ((H:Int)+delta f i-delta f (anchor right w.length)).toNat

variable {s : State} {a n i : Nat} {w : Word}

theorem step_total (s : State) (k : Nat) :
    (cost s (k+1):Int)=(cost s k:Int)+(if hit s k then -1 else 1) := by
  have hn := RankFive.changed s k
  have ho := XorArea.nodup s k
  have hd := XorArea.nodup s (k+1)
  unfold cost hit
  split
  · rename_i h
    have hp := of_decide_eq_true h
    have := RankFive.remove ho hd hp (fun hw => hn.mp hw hp)
      (fun _ he => (RankFive.fixed he).symm)
    omega
  rename_i h
  have hp : (run s k).pos∉support s k := fun hx => h (decide_eq_true hx)
  have := RankFive.remove hd ho (hn.mpr hp) hp (fun _ he => RankFive.fixed he)
  omega

theorem integrate {f : Nat → Bool} (h : ∀ j, j<n → f j=hit s (a+j)) (hi : i≤n) :
    (cost s (a+i):Int)=(cost s a:Int)+delta f i := by
  induction i with
  | zero => simp [delta]
  | succ i ih =>
    rw [←Nat.add_assoc,step_total,ih (by omega),delta,h _ (by omega)]
    omega

theorem recover (h : Pattern (replay w) (run s a) n) (hw : w.length=n)
    (hi : i≤n) (right : Bool) :
    read right (cost s (a+anchor right n)) w (mask s a n right) i=cost s (a+i) := by
  have hs := fun j (hj : j<n) => sign h hw hj right
  have hi' := integrate hs hi
  have ha := integrate hs (show anchor right n≤n by unfold anchor;split <;> omega)
  unfold read
  rw [hw]
  dsimp only
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
