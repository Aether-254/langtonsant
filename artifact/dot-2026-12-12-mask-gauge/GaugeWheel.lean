import GaugePhase

/-!
# The full necklace of every accepted root at a fixed mask
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Track.Spindle

/-- Test only that the other vertex is accepted with some first return
    and carries some rotation of the original read root. No stride or
    congruence condition is imposed here. -/
def Necklace (m : List Bool) (z k y : Nat) :=
  ∃ j, Accept m y j ∧ ∃ i, label m y j=reroot (label m z k) i

variable {m : List Bool} {z y k j i : Nat}

theorem aligned (hm : Primitive m) (hz : Accept m z k) (hy : Accept m y j)
    (he : label m y j=reroot (label m z k) i) : j=k ∧ m.length∣i := by
  have hs := congrArg List.length he
  rw [phase_size,label_size,label_size] at hs
  have hp := half_pos hm.1
  have hw := Turns.joint hm hy
  rw [he] at hw
  have hd := (preserve (Turns.joint hm hz) i).mp hw
  rw [shrink_fixed hm] at hd
  exact ⟨Nat.mul_left_cancel (by omega : 0<2*half m.length) hs,hd⟩

theorem full (hm : Primitive m) (hz : Accept m z k) :
    Necklace m z k y ↔ Turns.Family m z k y := by
  constructor
  · rintro ⟨j,hy,i,he⟩
    obtain ⟨rfl,n,rfl⟩ := aligned hm hz hy he
    exact ⟨hy,n,he⟩
  rintro ⟨hy,i,he⟩
  exact ⟨k,hy,_,he⟩

theorem one (hm : Primitive m) (hz : Accept m z k) (he : m.length%2=0) :
    Necklace m z k y ↔ Turns.Visit m z y :=
  (full hm hz).trans (Turns.even hm hz he)

theorem two (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0) :
    ∃ u, Turns.Companion m z k u ∧
      (∀ y, Necklace m z k y ↔ Turns.Visit m z y ∨ Turns.Visit m u y) ∧
      (∀ y, ¬(Turns.Visit m z y ∧ Turns.Visit m u y)) := by
  obtain ⟨u,hu,ha,hb,_⟩ := Turns.odd_pair hm hz ho
  exact ⟨u,hu,fun _ => (full hm hz).trans (ha _),hb⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.aligned
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.full
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.one
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.two
