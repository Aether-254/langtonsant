import GaugeZero

/-!
# A two-pass geometric decoder using the read word only
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Span

/-- Pose and extrema from read turns. Start at the origin facing east. -/
def follow (w : List Bool) : Nat → Stencil.Trace
  | 0 => Stencil.origin .east
  | n+1 => Stencil.advance (follow w n) n (atBit w n)

/-- Only the second lap is returned, in departure order. -/
def profile (w : List Bool) :=
  let a := follow w (w.length+w.length)
  (List.range w.length).map (fun i => a.marks.contains (w.length+i))

def sight (w : List Bool) (n : Nat) :=
  let a := follow w n
  Stencil.beyond a (move a.pos (turn (atBit w n) a.dir))

variable {w : List Bool} {n i : Nat}

theorem size (w : List Bool) : (profile w).length=w.length := by simp [profile]

theorem marks_lt (w : List Bool) (h : i∈(follow w n).marks) : i<n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [follow,Stencil.advance] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|hh
      · omega
      exact Nat.lt_succ_of_lt (ih hh)
    exact Nat.lt_succ_of_lt (ih h)

theorem at_mark (w : List Bool) (hi : i<n) :
    i∈(follow w n).marks ↔ sight w i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i
      have hn : n∉(follow w n).marks := fun h => Nat.lt_irrefl n (marks_lt w h)
      simp only [follow,Stencil.advance,sight]
      split <;> simp_all
    have hh := ih (by omega)
    simp only [follow,Stencil.advance]
    split <;> simp [he,hh]

theorem profile_at (w : List Bool) (hi : i<w.length) :
    atBit (profile w) i=sight w (w.length+i) := by
  rw [atBit,size,Nat.mod_eq_of_lt hi]
  unfold profile
  simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (at_mark w (by omega)))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.marks_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.at_mark
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.profile_at
