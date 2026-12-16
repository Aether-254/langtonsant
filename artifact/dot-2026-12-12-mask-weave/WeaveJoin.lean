import WeavePanel

/-!
# Exact concatenation of whole or sparsely sampled transcript prefixes
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

/-- The jth sample is the vertex after d*j edges. -/
def samples (x : Nat → Nat) (d n : Nat) :=
  (List.range n).map fun j => x (d*j)

def join (m : List Bool) (d : Nat) (xs : List Nat) :=
  xs.flatMap fun z => slice m z (tick (half m.length) d)

def gather (m : List Bool) (xs : List Nat) := xs.flatMap (chunk m)

def gatherAt (m : List Bool) (d k : Nat) (xs : List Nat) :=
  (join m d xs).take (tick (half m.length) k)

variable {m : List Bool} {x : Nat → Nat} {d k n : Nat}

theorem assembled (hx : Path (advance m) x)
    (hd : tick (half m.length) d≤window (half m.length) (fee m)) (n : Nat) :
    join m d (samples x d n)=panel (body m (x 0)) (tick (half m.length) (d*n)) := by
  induction n with
  | zero => simp [join,samples,panel,tick]
  | succ n ih =>
    rw [samples,List.range_succ,List.map_append,List.map_singleton,
      join,List.flatMap_append,List.flatMap_singleton,slice_eq hx hd]
    change join m d (samples x d n) ++ _=_
    rw [ih,append,Nat.mul_succ d n,tick_add]

theorem all (hx : Path (advance m) x) (k : Nat) :
    gather m ((List.range k).map x)=panel (body m (x 0)) (tick (half m.length) k) := by
  have hu : tick (half m.length) 1≤window (half m.length) (fee m) := by
    rw [tick,Nat.mul_one]
    exact fits (raw hx)
  have he := assembled hx hu k
  simp only [join,samples,tick,Nat.mul_one,Nat.one_mul] at he
  exact he

theorem sparse (hx : Path (advance m) x)
    (hd : tick (half m.length) d≤window (half m.length) (fee m)) (hn : k≤d*n) :
    gatherAt m d k (samples x d n)=panel (body m (x 0)) (tick (half m.length) k) := by
  rw [gatherAt,assembled hx hd,panel,←List.map_take,List.take_range,
    Nat.min_eq_left (tick_mono _ hn)]
  rfl

theorem ninth (hx : Path (advance m) x) (k : Nat) :
    gatherAt m 9 k (samples x 9 ((k+8)/9))=
      panel (body m (x 0)) (tick (half m.length) k) :=
  sparse hx (broad ((raw hx).rail 0)) (by omega)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.assembled
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.all
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.sparse
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.ninth
