import BeamParity

/-!
# One transverse-return bit for the remaining parity-pure masks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

/-- True iff the measured transverse coordinate has returned.
The axis is perpendicular to the move on the marked departure. -/
def returns (v : View) (t : Nat) (w : Point) : Bool :=
  if arrivalX v.s t then w.2==0 else w.1==0

variable {v : View} {T q d i j : Nat} {w : Point}

private theorem differing (s : State) (T : Nat)
    (hh : arrivalX s (T+i)≠arrivalX s (T+j)) : i%2≠j%2 := by
  intro he
  rw [arrival_shift,arrival_shift,he] at hh
  exact hh rfl

private theorem horizontal (hx : Active v T q) :
    ∃ i<2*q, v.front (T+i) ∧ arrivalX v.s (T+i)=true := by
  obtain ⟨i,hi,he⟩ := hx
  rw [(record_axes _ _ _ v.c v.d _).1,Bool.and_eq_true] at he
  exact ⟨_,hi,he⟩

private theorem vertical (hy : Active v.yaw T q) :
    ∃ i<2*q, v.front (T+i) ∧ arrivalX v.s (T+i)=false := by
  obtain ⟨i,hi,he⟩ := hy
  change newColumn (rotateState .east v.s) v.c v.d (T+i)=true at he
  rw [(record_axes _ v.a v.b _ _ _).2,Bool.and_eq_true,Bool.not_eq_true'] at he
  exact ⟨_,hi,he⟩

theorem cover_iff (hd : d<q) (hm : v.front (T+d)) :
    Covers v T q w ↔ Mixed v T q ∨ returns v (T+d) w=true := by
  constructor
  · intro hc
    by_cases hr : returns v (T+d) w=true
    · exact Or.inr hr
    left
    cases hx : arrivalX v.s (T+d) with
    | true =>
      have hv : w.2≠0 := by simpa [returns,hx] using hr
      obtain ⟨j,hj,he,hy⟩ := vertical (hc.2 hv)
      exact ⟨d,hd,j,hj,differing v.s T (by rw [hx,hy];decide),hm,he⟩
    | false =>
      have hv : w.1≠0 := by simpa [returns,hx] using hr
      obtain ⟨j,hj,he,hy⟩ := horizontal (hc.1 hv)
      exact ⟨d,hd,j,hj,differing v.s T (by rw [hx,hy];decide),hm,he⟩
  rintro (ha|hr)
  · exact ⟨fun _ => ha.both.1,fun _ => ha.both.2⟩
  unfold View.front at hm
  cases hx : arrivalX v.s (T+d) with
  | true =>
    have hv : w.2=0 := by simpa [returns,hx] using hr
    refine ⟨fun _ => ⟨d,by omega,?_⟩,fun h => (h hv).elim⟩
    rw [(record_axes _ _ _ v.c v.d _).1,hm,hx];rfl
  | false =>
    have hv : w.1=0 := by simpa [returns,hx] using hr
    refine ⟨fun h => (h hv).elim,fun _ => ⟨d,by omega,?_⟩⟩
    change newColumn (rotateState .east v.s) v.c v.d (T+d)=true
    rw [(record_axes _ v.a v.b _ _ _).2,hm,hx];rfl

theorem Fits.one_bit (hf : Fits v T q (high T q)) (hl : v.Legit)
    (hd : d<q) (hm : v.front (T+d)) (hi : i<j) (hj : j≤budget q)
    (he : name v (T+d) q i=name v (T+d) q j) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ Mixed v T q ∨
      returns v (T+d) (vector v.s (first T d q i) (span q i j))=true :=
  (hf.support_test hl hd hm hi hj he).trans (cover_iff hd hm)

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cover_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.one_bit
