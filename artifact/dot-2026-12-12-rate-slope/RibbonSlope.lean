import RibbonSlopeTail

/-!
# Conditional finite Hamming criterion at slope 260

The comparison is against the actual historical record process,
not against an arbitrarily corrupted signal. For arbitrary start,
phase and initial ink rectangle, the additive budget is 3361.
All physical conclusions here take the separate Plans premise.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

variable {s : State} {a b c d : Int} {t p n u q m : Nat}

theorem stable (proof : Plans) (hs : InkRectangle s a b c d)
    (hn : 260*errors s a b c d t p n+3361≤n)
    (hm : 260*errors s a b c d t p n+3361≤m+452) :
    errors s a b c d t p m=errors s a b c d t p n := by
  obtain ⟨r,hr,_,hf,_⟩ := tail proof hs hn
  exact (errors_stop hf (by omega : r≤m)).trans (errors_stop hf (by omega : r≤n)).symm

theorem phase (hs : InkRectangle s a b c d) (proof : Plans)
    (hn : 260*errors s a b c d t p n+3361≤n)
    (hm : 260*errors s a b c d u q m+3361≤m) :
    (p+u)%104=(q+t)%104 := by
  obtain ⟨r,_,hr,hx,h⟩ := protect hs hn
  obtain ⟨k,_,hk,hy,h'⟩ := protect hs hm
  have he := (h.phase proof hs hx).alignment (h'.phase proof hs hy)
  omega

theorem phase_iff (hs : InkRectangle s a b c d) (proof : Plans) :
    (∃ n, 260*errors s a b c d t p n+3361≤n) ↔
      ∃ r, ∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i) := by
  constructor
  · rintro ⟨_,hn⟩
    obtain ⟨r,_,_,hf,_⟩ := tail proof hs hn
    exact ⟨r,hf⟩
  rintro ⟨r,hf⟩
  let n := r+(260*errors s a b c d t p r+3361)
  exact ⟨n,by rw [errors_stop hf (Nat.le_add_right r _)];unfold n;omega⟩

theorem standard_iff (hs : InkRectangle s a b c d) (proof : Plans) :
    (∃ t p n, 260*errors s a b c d t p n+3361≤n) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  constructor
  · rintro ⟨_,_,_,hn⟩
    obtain ⟨_,_,_,_,v,hv,_,hh⟩ := tail proof hs hn
    exact ⟨_,v,hv,hh⟩
  rintro ⟨_,_,_,hh⟩
  obtain ⟨u,h⟩ := signal_of_standard hh a b c d
  refine ⟨u+94,0,(phase_iff hs proof).mpr ⟨0,?_⟩⟩
  intro i _
  rw [Nat.add_assoc,h,standardPulse,beat]
  omega

theorem rate (hs : InkRectangle s a b c d) (proof : Plans)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v)
    (t p n : Nat) :
    n≤260*errors s a b c d t p n+3360 := by
  have he : ¬260*errors s a b c d t p n+3361≤n :=
    fun h => hn ((standard_iff hs proof).mp ⟨_,_,_,h⟩)
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.stable
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.phase_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.standard_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.rate
