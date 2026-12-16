import BasinDuoLeg

/-!
# No pair straddles the terminal first arrival

At most one ordinate at or beyond the first target is seen through
time N. Both extreme neighbors therefore lie strictly below the
target column, and their two actual visits precede N.
-/
namespace LangtonsAnt.Basin.Duo
open Grid Flood

variable {s : State} {N : Nat} {c L y : Int}

theorem ends (h : Nine s N c) : ∃ y, Ends s N c y := by
  obtain ⟨i,j,hi,hj,h₀,h₁,hz⟩ := h
  have hi' : Hit s N c (run s i).pos.2 := ⟨i,by omega,Prod.ext h₀ rfl⟩
  have hj' : Hit s N c (run s j).pos.2 := ⟨j,hj,Prod.ext h₁ rfl⟩
  by_cases hh : (run s i).pos.2≤(run s j).pos.2
  · exact ⟨_,hi',by rwa [show (run s i).pos.2+9=(run s j).pos.2 by omega]⟩
  exact ⟨_,hj',by rwa [show (run s j).pos.2+9=(run s i).pos.2 by omega]⟩

theorem Ends.nine (h : Ends s N c y) : Nine s N c := by
  obtain ⟨⟨i,hi,hu⟩,⟨j,hj,hv⟩⟩ := h
  have hn : i≠j := by intro h;subst j;rw [hu,Prod.mk.injEq] at hv;omega
  by_cases h : i<j
  · exact ⟨i,j,h,hj,by rw [hu],by rw [hv],by rw [hu,hv];dsimp;omega⟩
  exact ⟨j,i,by omega,hi,by rw [hv],by rw [hu],by rw [hv,hu];dsimp;omega⟩

theorem cut (he : Spray.First s L N) (hc : c<L) (h : Hit s (N+1) c y) :
    Hit s N c y := by
  obtain ⟨i,hi,hp⟩ := h
  have hh : i≠N := by intro hh;subst i;have := he.1;rw [hp] at this;dsimp at this;omega
  exact ⟨i,by omega,hp⟩

theorem Ends.before (h : Ends s (N+1) c y) (he : Spray.First s L N) : c<L := by
  obtain ⟨⟨i,hi,hp⟩,⟨j,hj,hr⟩⟩ := h
  by_cases ht : i<N
  · have := he.2 _ ht
    rwa [hp] at this
  by_cases hu : j<N
  · have := he.2 _ hu
    rwa [hr] at this
  rw [show i=j by omega,hr,Prod.mk.injEq] at hp
  omega

theorem Ends.pair (h : Ends s N c y) (he : Spray.First s L N)
    (hs : s.pos.1<c) (hc : Clear s c) (hw : Wharf.Slim s N c 9) :
    mate s c y<L ∧ Ends s N (mate s c y) y := by
  have hl : c<L := by
    obtain ⟨i,hi,hp⟩ := h.1
    have := he.2 i hi
    rwa [hp] at this
  have h₀ : Ends s (N+1) (mate s c y) y := by
    refine ⟨low hs hc h.1 ?_,high hs hc h.2 ?_⟩
    · intro hu
      have := hw (cut he hl hu) h.2
      omega
    intro hu
    have := hw h.1 (cut he hl hu)
    omega
  have hh := h₀.before he
  exact ⟨hh,cut he hh h₀.1,cut he hh h₀.2⟩

end LangtonsAnt.Basin.Duo
