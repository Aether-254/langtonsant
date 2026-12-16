import WeavePrice

/-!
# Decode any available transcript prefix at its exact launch
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

open Span Punch.Bright

def slice (m : List Bool) (z n : Nat) :=
  (Code.bits (window (half m.length) (fee m)) (decode m z)).take n

def chunk (m : List Bool) (z : Nat) := slice m z (2*half m.length)

variable {m : List Bool} {x : Nat → Nat} {N : Nat}

theorem slice_eq (hx : Path (advance m) x)
    (hn : N≤window (half m.length) (fee m)) (i : Nat) :
    slice m (x i) N=panel (run (body m (x 0)) (tick (half m.length) i)) N := by
  let p := half m.length
  let a := fee m
  have hc : code p a (run (body m (x 0)) (tick p i))=decode m (x i) := (raw hx).index i
  unfold slice
  rw [←hc,code_bits,Punch.tape_panel,panel,←List.map_take,List.take_range,
    Nat.min_eq_left hn]
  rfl

theorem nine (hx : Path (advance m) x) (i : Nat) :
    slice m (x i) (tick (half m.length) 9)=
      panel (run (body m (x 0)) (tick (half m.length) i)) (tick (half m.length) 9) :=
  slice_eq hx (broad ((raw hx).rail i)) i

theorem chunk_eq (hx : Path (advance m) x) (i : Nat) :
    chunk m (x i)=panel (run (body m (x 0)) (tick (half m.length) i)) (2*half m.length) :=
  slice_eq hx (fits (raw hx)) i

theorem append (s : State) (i j : Nat) :
    panel s i ++ panel (run s i) j=panel s (i+j) := by
  unfold panel
  rw [List.range_add,List.map_append,List.map_map]
  have hh : readColor (run s i)=(readColor s ∘ fun n => i+n) := funext fun n => read_at s i n
  rw [hh]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.slice_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.nine
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.chunk_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.append
