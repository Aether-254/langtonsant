import TurnArrival

/-!
# A forward-only decoder with no prehistory and no future read input
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

open Corner.Tip

def choose (p a : Nat) (d : Direction) (i r : Nat) : Bool :=
  if i∈holes p a then false else
  if i∈extras p a then eastBit d else decide (r%2=1)

def discard (p a i r : Nat) := if i∈holesAll p a then r else r/2

def restore (p a : Nat) : Direction → List Nat → Nat → List Bool
  | _,[],_ => []
  | d,i::is,r =>
    let b := choose p a d i r
    b::restore p a (turn b d) is (discard p a i r)

theorem restore_size (p a : Nat) (d : Direction) (xs : List Nat) (r : Nat) :
    (restore p a d xs r).length=xs.length := by
  induction xs generalizing d r with
  | nil => rfl
  | cons i xs ih =>
    rw [restore]
    exact congrArg Nat.succ (ih _ _)

def encoded (p a : Nat) (s : State) (xs : List Nat) :=
  pack (readColor s) (free (holesAll p a) xs)

variable {p a i : Nat} {s : State}

theorem silent (s : State) (xs : List Nat) (h : i∈holesAll p a) :
    encoded p a s (i::xs)=encoded p a s xs := by
  rw [encoded,free,List.filter_cons_of_neg (by simp [h])]
  rfl

theorem consume (s : State) (xs : List Nat) (h : i∉holesAll p a) :
    encoded p a s (i::xs)=2*encoded p a s xs+(if readColor s i then 1 else 0) := by
  rw [encoded,free,List.filter_cons_of_pos (by simp [h]),pack]
  rfl

theorem head (h : Rail s p a) (i : Nat) (xs : List Nat) :
    choose p a (run s i).dir i (encoded p a s (i::xs))=readColor s i := by
  unfold choose
  by_cases hh : i∈holes p a
  · rw [ite_eq_left hh,omitted h hh]
  by_cases ht : i∈extras p a
  · rw [ite_eq_right hh,ite_eq_left ht,incoming h ht]
  rw [ite_eq_right hh,ite_eq_right ht,consume _ _ (by simp [holesAll,hh,ht])]
  cases readColor s i <;> simp

theorem tail (s : State) (p a i : Nat) (xs : List Nat) :
    discard p a i (encoded p a s (i::xs))=encoded p a s xs := by
  unfold discard
  split
  · next h => exact silent _ _ h
  next h =>
    rw [consume _ _ h]
    split <;> omega

theorem step_dir (s : State) (i : Nat) :
    turn (readColor s i) (run s i).dir=(run s (i+1)).dir := by
  rw [run_succ];rfl

theorem restore_encoded (h : Rail s p a) (i n : Nat) :
    let xs := List.range' i n
    restore p a (run s i).dir xs (encoded p a s xs)=xs.map (readColor s) := by
  dsimp only
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,restore,List.map_cons]
    rw [head h,tail,step_dir,ih]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.restore_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.silent
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.consume
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.head
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.tail
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.step_dir
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.restore_encoded
