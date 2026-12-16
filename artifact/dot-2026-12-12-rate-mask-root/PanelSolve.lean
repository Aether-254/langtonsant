import PanelPhysical

/-!
# Solve after collapsing the literal input to its primitive prefix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord Span

def solve (l : List Bool) := seek (shrink l)

def accepts (l : List Bool) := (solve l).isSome

variable {l : List Bool} {r k T : Nat} {v : View}

theorem accepts_iff (l : List Bool) : accepts l=true ↔ Occurs l :=
  (decides_iff (shrink l)).trans (shrink_occurs l)

theorem accepts_eq (l : List Bool) : accepts l=decides l := by
  rw [Bool.eq_iff_iff,accepts_iff,decides_iff]

theorem record_roots (hq : 0<l.length) (h : Pattern v T l) (R : Nat) :
    (∃ u, SignalCycle v.s v.a v.b v.c v.d u R) ↔ rootLen l∣R := by
  rw [←shrink_length hq]
  exact (shrink_primitive hq).period (shrink_pattern.mpr h)

theorem solved (h : solve l=some (r,k)) :
    let m := shrink l
    let p := half m.length
    let a := fee m
    let f := seed p a r
    let P := tick p k
    let U := P+(2*p-anchor m-1)
    let w := vector f.toState 0 P
    0<l.length ∧ r<limit p a ∧ 0<k ∧ k≤limit p a ∧
      f.black.length≤window p a ∧ 0<w.1 ∧ w.1=↑(k*a) ∧ w.2.natAbs=k*(amount m-a) ∧
      HighwayFrom f.toState 0 P w ∧ Pattern (boxed f) U l ∧
      LeastReadPeriod P (readColor f.toState) ∧
      ∀ R, (Echo f.toState R ↔ P∣R) ∧ (Travel f.toState R ↔ P∣R) ∧
        ((∃ u, SignalCycle f.toState (boxed f).a (boxed f).b (boxed f).c (boxed f).d u R)
          ↔ rootLen l∣R) := by
  change seek (shrink l)=some (r,k) at h
  obtain ⟨hm,hr,hk,hu,hs,_,_,hg,_,hv⟩ := result h
  have hq := (shrink_size l).mp hm
  have hx := shrink_pattern.mp hv
  have hl := least h (shrink_primitive hq)
  obtain ⟨hb,hw,hy⟩ := drift h
  exact ⟨hq,hr,hk,hu,hs,hb,hw,hy,hg,hx,hl,fun R => ⟨(root_spectrum hl R).1,
    (root_spectrum hl R).2.1,record_roots hq hx R⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.accepts_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.accepts_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.record_roots
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.solved
