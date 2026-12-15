import QuietExact

/-!
# Rewinding a finite realization

A rewind by r adds at most r initially black sites. Its initial
segment is not assumed to be white, or quiet. Only its last state,
the original finite seed, is prescribed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open TimeReversal

def rewind (s : State) (r : Nat) := reverseC (run (reverseC s) r)

variable {s : State} {f : FiniteState} {r : Nat}

theorem rewind_run (s : State) (r : Nat) : run (rewind s r) r=s := by
  have h := run_reverseC_run (reverseC s) 0 r
  rw [Nat.zero_add,run_zero,reverseC_involutive] at h
  exact h

theorem prior (he : run s r=f.toState) :
    ∃ g : FiniteState, g.toState=s ∧ g.black.Nodup ∧ g.black.length≤f.black.length+r := by
  let D := f.black ++ (List.range r).map (fun i => (run s i).pos)
  have hs : ∀ p, s.board p=true → p∈D := by
    intro p hp
    by_cases h : ∃ i<r, (run s i).pos=p
    · obtain ⟨i,hi,ht⟩ := h
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,ht⟩))
    have ht := board_unchanged_of_avoids s p r
      (fun i hi hh => h ⟨i,hi,hh⟩)
    rw [he,hp] at ht
    exact List.mem_append.mpr (Or.inl (of_decide_eq_true ht))
  obtain ⟨g,hn,hg⟩ := finiteSupport_representation s ⟨D,hs⟩
  have hh : g.black⊆D := by
    intro p hp
    apply hs
    rw [←hg]
    exact decide_eq_true hp
  refine ⟨g,hg,hn,?_⟩
  have hu := hn.length_le_of_subset hh
  simpa only [D,List.length_append,List.length_map,List.length_range] using hu

theorem finite_rewind (f : FiniteState) (r : Nat) :
    ∃ g : FiniteState, run g.toState r=f.toState ∧ g.black.Nodup ∧
      g.black.length≤f.black.length+r := by
  have ht := rewind_run f.toState r
  obtain ⟨g,hg,hn,hc⟩ := prior ht
  exact ⟨g,by rwa [hg],hn,hc⟩

theorem future (f : FiniteState) (r : Nat) :
    (f.run r).black.length≤f.black.length+r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [FiniteState.run]
    change (toggleCells (f.run r).black (f.run r).pos).length≤_
    rw [toggleCells]
    split
    · exact Nat.le_trans (List.length_filter_le _ _) (by omega)
    · rw [List.length_cons]
      omega

end LangtonsAnt.BlackCountBound.Sluice.Width
