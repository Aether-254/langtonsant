import RunDistinct

/-!
# A tail-recursive first-success interface without a list of all vertices
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

open Punch.Bright

def go (f : Nat → Option Nat) (z : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | n+1,y,t =>
    match f y with
    | none => none
    | some w => if w=z then some (t+1) else go f z n w (t+1)

theorem go_eq (f : Nat → Option Nat) (z n y t : Nat) :
    go f z n y t=(chase f z n y).map (fun k => t+k) := by
  induction n generalizing y t with
  | zero => rfl
  | succ n ih =>
    rw [go,chase]
    cases he : f y with
    | none => rfl
    | some w =>
      by_cases hw : w=z
      · simp [hw]
      simp only [ite_eq_right hw,ih]
      cases chase f z n w with
      | none => rfl
      | some k =>
        simp only [Option.map_some]
        congr 1;omega

def probe (m : List Bool) (z : Nat) : Option (Nat × Nat) :=
  if m.contains true && allowed m 0 && allowed m 1 then
    match go (advance m) z (book.ceiling m) z 0 with
    | none => none
    | some k =>
      if seen (boxed (ticket m z)) m (anchor m) (tick (half m.length) k)
      then some (z,k) else none
  else none

theorem probe_eq (m : List Bool) : probe m=entry m := by
  funext z
  rw [probe,entry,graph,go_eq]
  simp only [Nat.zero_add]
  split
  · cases chase (advance m) z (book.ceiling m) z with
    | none => rfl
    | some k =>
      simp only [Option.map_some]
      split <;> rfl
  rfl

def race (f : Nat → Option (Nat × Nat)) : Nat → Nat → Option (Nat × Nat)
  | 0,_ => none
  | n+1,z =>
    match f z with
    | some q => some q
    | none => race f n (z+1)

theorem race_eq (f : Nat → Option (Nat × Nat)) (n z : Nat) :
    race f n z=(List.range' z n).findSome? f := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [race,List.range'_succ,List.findSome?_cons]
    cases f z with
    | none => exact ih _
    | some _ => rfl

def stream (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    race (probe m) (card m) 0
  else none

theorem stream_eq (l : List Bool) : stream l=solve l := by
  unfold stream solve
  dsimp only
  rw [race_eq,probe_eq,←List.range_eq_range']

theorem stream_iff (l : List Bool) : (stream l).isSome=true ↔ Occurs l := by
  rw [stream_eq,solve_iff]

theorem stream_valid {l : List Bool} {z k : Nat} (h : stream l=some (z,k)) :
    Accept (shrink l) z k :=
  solve_valid ((stream_eq _).symm.trans h)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.go_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.probe_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.race_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.stream_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.stream_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.stream_valid
