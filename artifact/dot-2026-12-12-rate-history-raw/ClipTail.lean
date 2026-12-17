import ClipTransfer

/-!
# Prescribed phase equivalence and exact observations arbitrarily late
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

variable {s : State} {z p : Box} {t j : Nat}

theorem phase_iff (proof : Ribbon.Routes) (hz : Legit s z) (p : Box) (t j : Nat) :
    (∃ n, Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) ↔
      ∃ r, MatchFrom s p t j r := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨r,h⟩ := raw proof hz p t j n hn
    exact ⟨r+529,h.original⟩
  rintro ⟨r,hr⟩
  let n := r+Ribbon.budget (miss s p t j r+gap (anchor s) z)
  have hx : miss s p t j n=miss s p t j r :=
    Ribbon.errors_stop (s:=s) (a:=p.a) (b:=p.b) (c:=p.c) (d:=p.d) (t:=t) (p:=j)
      hr (by dsimp [n];omega)
  exact ⟨n,by rw [hx];dsimp [n];omega⟩

/-- On a standard orbit the same time, chosen for the raw box p and
phase j, yields zero defects for every tested length. -/
theorem Standard.quiet (h : Standard s) (p : Box) (j A : Nat) :
    ∃ t≥A, ∀ n, miss s p t j n=0 := by
  obtain ⟨T,v,_,hh⟩ := h
  obtain ⟨u,he⟩ := signal_of_standard hh p.a p.b p.c p.d
  refine ⟨u+(94+j+104*A),by omega,fun n => ?_⟩
  rw [miss_eq,Ribbon.zero_errors]
  intro i _
  rw [Nat.add_assoc,he,standardPulse,Ribbon.beat]
  omega

theorem fixed_box_iff (proof : Ribbon.Routes) (hz : Legit s z) (p : Box) (j : Nat) :
    (∀ A, ∃ t≥A, ∀ n, miss s p t j n=0) ↔ Standard s := by
  refine ⟨fun h => ?_,fun g => g.quiet p j⟩
  obtain ⟨t,_,he⟩ := h 0
  let n := Ribbon.budget (0+gap (anchor s) z)
  obtain ⟨_,hx⟩ := raw proof hz p t j n (by rw [he];exact Nat.le_refl _)
  exact hx.standard

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.phase_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Standard.quiet
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.fixed_box_iff
