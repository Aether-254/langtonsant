import SignWallMotion

/-!
# Common signed drift on finite clean windows

The late translating word can be aligned to the entire clean
window. A single rotation carries its shift to every P-spaced
pair in the window, including a pair ending at the next contact.
-/

namespace LangtonsAnt.SignTrace.Wall

variable {s : State} {X : List Point} {T P a n : Nat}

theorem stride (h : Driven s X T P) (ha : T≤a) (hx : Clear s X a n) :
    ∃ d : Point, d≠(0,0) ∧ ∀ i, i+P≤n →
      (run s (a+i+P)).pos=addPoint (run s (a+i)).pos d ∧
      (run s (a+i+P)).dir=(run s (a+i)).dir := by
  obtain ⟨b,v,hv,he⟩ := match_late h ha hx
  obtain ⟨r,u,hr⟩ := rigid he
  refine ⟨rotatePoint r v,?_,?_⟩
  · intro hh
    have hz := congrArg (rotatePoint (inverseRotation r)) hh
    rw [rotatePoint_inverse,rotatePoint_zero] at hz
    exact hv.drift_ne_zero h.1 hz
  intro i hi
  have hp := hv (b+i) (by omega)
  change (run s (b+i+P)).pos=addPoint (run s (b+i)).pos v ∧ _ at hp
  rw [Nat.add_assoc,(hr _ hi).1,(hr _ hi).2,←Nat.add_assoc b,
    hp.1,hp.2,rotatePoint_add,←addPoint_assoc,(hr i (by omega)).1,(hr i (by omega)).2]
  exact ⟨rfl,rfl⟩

theorem midpoint (h : Driven s X T P) (ha : T≤a) (hx : Clear s X a (2*P)) :
    ∃ d : Point, (run s (a+P)).pos=addPoint (run s a).pos d ∧
      (run s (a+P+P)).pos=addPoint (run s (a+P)).pos d := by
  obtain ⟨d,_,hd⟩ := stride h ha hx
  exact ⟨d,(hd 0 (by omega)).1,(hd P (by omega)).1⟩

theorem parity (h : Driven s X T P) : P%2=0 := by
  obtain ⟨_,_,_,hv,_⟩ := late h
  have := hv.x_clock
  omega

end LangtonsAnt.SignTrace.Wall
