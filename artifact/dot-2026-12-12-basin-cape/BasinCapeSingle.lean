import BasinCapeCeiling

/-!
# Exact remaining one-hit edge hypothesis, one per sign

Besides ink and parity the cut remembers an occupied extremum of
both current and next columns. It permits at most one visit at the
exceptional height of the preceding column. These three facts are
about the actual orbit, not guesses about a local simulation.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

structure Single (s : State) (q : Bool) (X y : Int) : Prop where
  edge : Edge s 9 q X (base 9 q y)
  low : At s q X y
  flank : At s q (X+1) y
  single : Once s q (X-1) (y+3)

def Barrier (q : Bool) : Prop :=
  ∀ {s : State} {X y : Int} {N : Nat}, Tight s → Single s q X y →
    X+12≤(run s N).pos.1 → False

variable {s : State} {q : Bool} {X y : Int}

theorem flank (hs : s.pos.1<X) (hp : At s q X y) (hw : ¬At s q (X-1) y) :
    At s q (X+1) y := by
  obtain ⟨t,ht⟩ := hp
  have h0 : t≠0 := by intro he;rw [he,run_zero] at ht;rw [ht] at hs;exact Int.lt_irrefl _ hs
  obtain ⟨_,_,h₁,h₂,_⟩ := Gap.neighbors s (show 0<t by omega)
  rw [ht] at h₁ h₂
  rcases h₁ with hi|hi
  · exact False.elim (hw ⟨_,Prod.ext hi h₂⟩)
  exact ⟨_,Prod.ext hi h₂⟩

theorem Barrier.local (b : Barrier q) (ht : Tight s) (he : East s)
    (hs : s.pos.1<X) (hc : Clear s X) (hy : At s q X y)
    (ho : Once s q (X-1) (y+3)) : ∃ z, At s q (X-1) z ∧ z≤y+2 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,hz',hm⟩ := ht.thin.low (w:=9) hy
  have hw (c) (hh : At s q (X-1) c) : y+3≤c :=
    Int.le_of_not_gt fun h => hn ⟨c,hh,by omega⟩
  obtain ⟨N,hN⟩ := he (X+12)
  apply b ht (y:=z) _ hN
  refine ⟨ht.thin.edge hs hc hz hm (fun c h => by have := hw c h;omega),hz,
    flank hs hz (fun h => by have := hw _ h;omega),?_⟩
  by_cases h : z=y
  · rwa [h]
  intro i j hi _
  have := hw _ ⟨i,hi⟩
  omega

theorem Barrier.lift (b : Barrier q) (hf : FiniteSupport s.board)
    (he : East s) (ht : Tight s) : ∃ A, Lift s q A := by
  obtain ⟨A,ha,hc⟩ := DiagonalStrip.fresh_east_cut hf
  refine ⟨A,?_⟩
  intro X y hx hy
  by_cases h : Once s q (X-1) (y+3)
  · exact .inl (b.local ht he (by omega) (fun p hp => hc p (by omega)) hy h)
  exact .inr h

theorem laws (low : Barrier false) (high : Barrier true) : Law := by
  intro s hf he ht q
  cases q
  · exact low.lift hf he ht
  · exact high.lift hf he ht

end LangtonsAnt.Basin.Cape
