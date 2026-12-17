import ClassSignal

/-!
# Recover the standard phase from an ordered infinite record suffix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

open Track.Spindle

/-- Take the ordered primitive prefix. Its phase is not identified modulo
    cyclic relabelling until the explicit comparison with `base`. -/
def Standard (l : List Bool) := ∃ j<104, shrink l=reroot base j

variable {l : List Bool} {v : View} {T U j : Nat}

theorem unique (hi : j<104) {k : Nat} (hk : k<104)
    (hj : shrink l=reroot base j) (he : shrink l=reroot base k) : j=k := by
  have h := (Turns.phase_same prime j k).mp (hj.symm.trans he)
  rwa [size,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at h

theorem aligned (hl : 0<l.length) (h : Pattern v T l)
    (hp : Span.PulseFrom v.s v.a v.b v.c v.d U) :
    shrink l=reroot base ((T+104-U%104)%104) := by
  let n := T+l.length*(104*U)
  have ht : U≤n := by
    have hq := Nat.mul_le_mul_right (104*U) hl
    simp only [Nat.one_mul] at hq
    dsimp [n];omega
  have hm : Pattern v n l := pattern_advance h (Nat.dvd_mul_right _ _)
  have hb := (pattern_base.mpr hp).forward prime.1 (n-U)
  rw [Nat.add_sub_of_le ht] at hb
  have he : shrink l=reroot base (n-U) := by
    refine Gauge.literal (shrink_primitive hl) (prime.rerooted _) ?_
    rw [shrink_bits]
    exact funext (fun i => (hm i).symm.trans (hb i))
  have hn : n=T+104*(l.length*U) := by
    dsimp [n];rw [Nat.mul_left_comm]
  rw [he,Turns.phase_same prime,size,hn]
  omega

theorem restored (h : Pattern v T l) (he : shrink l=reroot base j) (hj : j<104) :
    Span.PulseFrom v.s v.a v.b v.c v.d (T+(104-j)) := by
  have ha := shrink_pattern.mpr h
  rw [he] at ha
  have hb := ha.restore prime.1
  rw [size,Nat.mod_eq_of_lt hj] at hb
  exact pattern_base.mp hb

theorem signal (hl : 0<l.length) (h : Pattern v T l) :
    Standard l ↔ Span.StandardSignal v.s v.a v.b v.c v.d := by
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨_,restored h he hj⟩
  rintro ⟨U,hp⟩
  exact ⟨_,Nat.mod_lt _ (by decide),aligned hl h hp⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.aligned
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.restored
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.signal
