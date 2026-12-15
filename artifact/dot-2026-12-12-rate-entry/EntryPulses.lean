import EntryRotation

/-!
# Short consecutive record pairs forced by a standard pulse train

At each aligned block after four cycles, the 10-step and 14-step
intervals have sufficient historical span on their respective axes.
The absolute direction of either record is immaterial.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U : Nat}

theorem PulseFrom.span_after (h : PulseFrom s a b c d U) (k : Nat) :
    2*k ≤ width s a b (U+104*k) ∧
    2*k ≤ width (rotateState .east s) c d (U+104*k) := by
  have hx : ∀ t, t≥U → newColumn s a b (t+104) = newColumn s a b t :=
    fun _ ht => (h.cycle.axes ht).1
  have hy : ∀ t, t≥U → newColumn (rotateState .east s) c d (t+104) =
      newColumn (rotateState .east s) c d t := fun _ ht => (h.cycle.axes ht).2
  have hu := rise_repeat hx (Nat.le_refl U) k
  have hv := rise_repeat hy (Nat.le_refl U) k
  rw [h.rises.1] at hu
  rw [h.rises.2] at hv
  unfold rise at hu hv
  omega

namespace Entry

def sequence (z : Bool) (i : Nat) : Prop :=
  if z then i%104=4 ∨ i%104=94 else i%104=37 ∨ i%104=47

theorem even_pair (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence true i)
    (hw : 7≤width s a b U) : Pair s a b (U+94) 14 := by
  refine ⟨by decide, Nat.le_trans hw (width_mono _ _ _ (Nat.le_add_right U 94)),
    (h 94).mpr (by simp [sequence]),?_,?_⟩
  · rw [Nat.add_assoc,h];simp [sequence]
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h]
  simp only [sequence,ite_true]
  omega

theorem odd_pair (h : ∀ i, newColumn s a b (U+i)=true ↔ sequence false i)
    (hw : 5≤width s a b U) : Pair s a b (U+37) 10 := by
  refine ⟨by decide, Nat.le_trans hw (width_mono _ _ _ (Nat.le_add_right U 37)),
    (h 37).mpr (by simp [sequence]),?_,?_⟩
  · rw [Nat.add_assoc,h];simp [sequence]
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h]
  simp only [sequence,Bool.false_eq_true,ite_false]
  omega

end Entry

open Entry

theorem PulseFrom.sequences (h : PulseFrom s a b c d U) (i : Nat) :
    (newColumn s a b (U+i)=true ↔ sequence (arrivalX s U) i) ∧
    (newColumn (rotateState .east s) c d (U+i)=true ↔ sequence (!arrivalX s U) i) := by
  obtain ⟨hx,hy⟩ := record_axes s a b c d (U+i)
  rw [hx,hy,Bool.and_eq_true,Bool.and_eq_true,h i,arrival_shift,standardPulse]
  cases arrivalX s U <;> split <;> simp [sequence] <;> omega

theorem PulseFrom.pairs (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) :
    arrival (run s (U+104*k+38)) 10=(uniqueTen,1) ∧
    arrival (run s (U+104*k+95)) 14∈alternatives := by
  obtain ⟨hx,hy⟩ := h.span_after k
  have hx' : Supported s a b := fun p hp => (hi p hp).1
  have hy' : Supported (rotateState .east s) c d :=
    fun p hp => (hi (rotatePoint (inverseRotation .east) p) hp).2
  have h' := (h.later k).sequences
  cases e : arrivalX s (U+104*k) <;> simp only [e,Bool.not_true,Bool.not_false] at h'
  · have ht := (odd_pair (fun i => (h' i).1) (by omega)).accepted hx'
    have hf := (even_pair (fun i => (h' i).2) (by omega)).accepted hy'
    rw [ten,List.mem_singleton] at ht
    rw [rotate_run,arrival_rotate,fourteen] at hf
    exact ⟨ht,hf⟩
  have ht := (odd_pair (fun i => (h' i).2) (by omega)).accepted hy'
  have hf := (even_pair (fun i => (h' i).1) (by omega)).accepted hx'
  rw [rotate_run,arrival_rotate,ten,List.mem_singleton] at ht
  rw [fourteen] at hf
  exact ⟨ht,hf⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.span_after
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.sequences
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.pairs
