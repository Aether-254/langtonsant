import RecordTags

/-!
# Necessary physical shape of a standard-looking enclosure signal

The observation forces translation on a finite-ink enclosure. Every
such translating period is 104m with drift (±2m,±2m), m positive.
This does not identify the read word or force m=1.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U t P : Nat} {v : Point}

theorem PulseFrom.shape (h : PulseFrom s a b c d U) (hh : HighwayFrom s t P v) :
    104∣P ∧ P=52*v.1.natAbs ∧ v.1.natAbs=v.2.natAbs := by
  obtain ⟨V,_,hc,_⟩ := event_schedule hh a b c d
  obtain ⟨hx,hy⟩ := h.cycle.even_mass (by decide) (by decide) hh (Nat.le_refl _)
  rw [h.rises.1] at hx
  rw [h.rises.2] at hy
  exact ⟨h.divides hc,by omega,by omega⟩

theorem StandardSignal.shape (h : StandardSignal s a b c d)
    (hp : 0<P) (hh : HighwayFrom s t P v) :
    ∃ m>0, P=104*m ∧ v.1.natAbs=2*m ∧ v.2.natAbs=2*m := by
  obtain ⟨_,hu⟩ := h
  obtain ⟨⟨m,hm⟩,hx,hy⟩ := hu.shape hh
  exact ⟨m,by omega,hm,by omega,by omega⟩

theorem StandardSignal.physical (h : StandardSignal s a b c d)
    (hi : InkRectangle s a b c d) :
    ∃ t m : Nat, ∃ v : Point, 0<m ∧ v.1.natAbs=2*m ∧ v.2.natAbs=2*m ∧
      HighwayFrom s t (104*m) v := by
  obtain ⟨u,p,w,hp,hh⟩ := h.translation hi
  obtain ⟨m,hm,rfl,hx,hy⟩ := h.shape hp hh
  exact ⟨u,m,w,hm,hx,hy,hh⟩

theorem StandardSignal.short (h : StandardSignal s a b c d)
    (hp : 0<P) (hh : HighwayFrom s t P v) (hs : P<208) :
    P=104 ∧ v.1.natAbs=2 ∧ v.2.natAbs=2 := by
  obtain ⟨m,hm,he,hx,hy⟩ := h.shape hp hh
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.shape
#print axioms LangtonsAnt.FinitePassage.Span.StandardSignal.shape
#print axioms LangtonsAnt.FinitePassage.Span.StandardSignal.physical
#print axioms LangtonsAnt.FinitePassage.Span.StandardSignal.short
