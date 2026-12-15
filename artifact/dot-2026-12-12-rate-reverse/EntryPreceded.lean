import EntryBacktrace

/-!
# An actual record supplies the predecessor condition
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

variable {s : State} {a b : Int} {r t n : Nat}

theorem Pair.east_backward (h : Pair s a b t n) (hs : Supported s a b)
    (hp : Pattern (run s (t+1)) n) (hr : t=r+4)
    (he : eastEnd s b t<(run s (t+1)).pos.1) : Preceded (run s r) n := by
  let v := (-(run s (t+1)).pos.1,-(run s (t+1)).pos.2)
  let u := translate v (run s r)
  have hu : run u 5=center (run s (t+1)) := by
    rw [show u=translate v (run s r) from rfl,translate_run,←run_add,show r+5=t+1 by omega]
    rfl
  have hg : Gap (run u 5) n := by rw [hu];exact h.normal hs he
  have hpast : (run u 2).pos.1<0 := by
    have hx := (head s a b (r+2)).2
    have hy := (edges_mono s a b (i:=r+2) (j:=t) (by omega)).2
    rw [show u=translate v (run s r) from rfl,translate_run,←run_add]
    change -(run s (t+1)).pos.1+(run s (r+2)).pos.1<0
    omega
  apply (Preceded.translate_iff v (run s r) n).mp
  apply hg.preceded hpast
  rw [hu,center_reads,center_pos]
  have hh := hp.1
  rw [arrival,(advance_east he).2] at hh
  exact hh

theorem Pair.backward (h : Pair s a b t n) (hs : Supported s a b)
    (hp : Pattern (run s (t+1)) n) (hr : t=r+4) : Preceded (run s r) n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · have hh : eastEnd (rotateState .south s) (-a) t <
        (run (rotateState .south s) (t+1)).pos.1 := by
      rw [(turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega
    have hp' : Pattern (run (rotateState .south s) (t+1)) n := by
      rwa [rotate_run,rotated]
    have hm := h.opposite.east_backward hs.opposite hp' hr hh
    rwa [rotate_run,Preceded.rotate_iff] at hm
  exact h.east_backward hs hp hr he

end LangtonsAnt.FinitePassage.Span.Entry

namespace LangtonsAnt.FinitePassage.Span
open Entry

variable {s : State} {a b c d : Int} {U : Nat}

theorem PulseFrom.preceded (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) :
    Preceded (run s (U+104*k+33)) 10 ∧ Preceded (run s (U+104*k+90)) 14 := by
  obtain ⟨hx,hy⟩ := h.span_after k
  obtain ⟨ht,hf⟩ := h.patterns hi hk
  have hx' : Supported s a b := fun p hp => (hi p hp).1
  have hy' : Supported (rotateState .east s) c d :=
    fun p hp => (hi (rotatePoint (inverseRotation .east) p) hp).2
  have h' := (h.later k).sequences
  cases e : arrivalX s (U+104*k) <;> simp only [e,Bool.not_true,Bool.not_false] at h'
  · have he := even_pair (fun i => (h' i).2) (by omega)
    have hp : Pattern (run (rotateState .east s) (U+104*k+95)) 14 := by
      rw [rotate_run,rotated];exact hf
    have hv := he.backward hy' hp (r:=U+104*k+90) rfl
    rw [rotate_run,Preceded.rotate_iff] at hv
    exact ⟨(odd_pair (fun i => (h' i).1) (by omega)).backward hx' ht rfl,hv⟩
  have he := odd_pair (fun i => (h' i).2) (by omega)
  have hp : Pattern (run (rotateState .east s) (U+104*k+38)) 10 := by
    rw [rotate_run,rotated];exact ht
  have hv := he.backward hy' hp (r:=U+104*k+33) rfl
  rw [rotate_run,Preceded.rotate_iff] at hv
  exact ⟨hv,(even_pair (fun i => (h' i).1) (by omega)).backward hx' hf rfl⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.backward
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.preceded
