import ClipTail

/-!
# Detecting standard motion by arbitrary raw observers and floating phases
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

variable {s : State} {z : Box}

theorem raw_iff (proof : Ribbon.Routes) (hz : Legit s z) :
    (∃ p t j n, Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) ↔
      Standard s := by
  constructor
  · rintro ⟨p,t,j,n,h⟩
    obtain ⟨_,he⟩ := raw proof hz p t j n h
    exact he.standard
  intro h
  obtain ⟨t,_,g⟩ := h.quiet z 0 0
  exact ⟨z,t,0,Ribbon.budget (0+gap (anchor s) z),by rw [g];exact Nat.le_refl _⟩

/-- No initial observer is specified; even the comparison phase may
depend on the requested surplus C. -/
theorem margin_iff (proof : Ribbon.Routes) (hs : FiniteSupport s.board) :
    (∀ C, ∃ p t j n, 312*miss s p t j n+C≤n) ↔ Standard s := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (Grid.least_iff s).mpr hs
    obtain ⟨p,t,j,n,he⟩ := h (312*gap (anchor s) z+3018)
    apply (raw_iff proof hz.legit).mp
    refine ⟨p,t,j,n,?_⟩
    unfold Ribbon.budget
    omega
  intro h C
  obtain ⟨t,_,he⟩ := h.quiet (anchor s) 0 0
  exact ⟨anchor s,t,0,C,by rw [he,Nat.mul_zero,Nat.zero_add];exact Nat.le_refl _⟩

theorem near_iff (proof : Ribbon.Routes) (hs : FiniteSupport s.board) :
    (∀ c N, ∃ n≥N, ∃ p t j, c*miss s p t j n<n) ↔ Standard s := by
  constructor
  · intro h
    apply (margin_iff proof hs).mp
    intro C
    obtain ⟨n,hn,p,t,j,he⟩ := h 624 (2*C)
    exact ⟨p,t,j,n,by omega⟩
  intro h c N
  obtain ⟨t,_,he⟩ := h.quiet (anchor s) 0 0
  exact ⟨N+1,by omega,anchor s,t,0,by rw [he,Nat.mul_zero];omega⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.raw_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.margin_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.near_iff
