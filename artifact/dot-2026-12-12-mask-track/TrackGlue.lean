import TrackPort

/-!
# Strong induction glues every infinite route, including boundary reads
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

variable {p a : Nat} {u : Nat → State}

/-- A possible board disagreement stays strictly west of the *fixed*
    target launch cut. At x exactly that cut, Guide already determines
    the read. Before M the edge supplies the direct comparison. -/
theorem Route.glue (h : Route u p a) (n i : Nat) :
    (window p a≤n → (u i).pos.1≤(run (u i) n).pos.1) ∧
    Guide (u (i+1)).pos.1 (delta (u i) (u (i+1)) p)
        (run (u (i+1)) n) (run (u i) (n+2*p)) ∧
    readColor (u (i+1)) n=readColor (u i) (n+2*p) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have hp := (h i).duration
    have hx (j : Nat) : window p a≤n → (u j).pos.1≤(run (u j) n).pos.1 := by
      intro hn
      by_cases hb : n<window p a+2*p
      · have hg := (h j).guard (n-window p a) (by omega)
        rwa [Nat.add_sub_of_le hn] at hg
      have he := (ih (n-2*p) (by omega) j).2.1.pose.1
      rw [Nat.sub_add_cancel (by omega)] at he
      have hh := (ih (n-2*p) (by omega) (j+1)).1 (by omega)
      have ht := (h j).anchor
      rw [he];dsimp only
      omega
    have hg : Guide (u (i+1)).pos.1 (delta (u i) (u (i+1)) p)
        (run (u (i+1)) n) (run (u i) (n+2*p)) := by
      cases n with
      | zero => simpa only [Nat.zero_add,run_zero] using
          (h i).starts (h (i+1)).toPort
      | succ n =>
        obtain ⟨_,ha,hb⟩ := ih n (by omega) i
        rw [show n+1+2*p=n+2*p+1 by omega]
        exact ha.next hb
    refine ⟨hx i,hg,?_⟩
    by_cases hn : n<window p a
    · exact (h i).reads n hn
    exact hg.color (hx (i+1) (by omega))

theorem Route.linked (h : Route u p a) (i : Nat) :
    Aligned (u i) (u (i+1)) (2*p) := by
  intro n
  rw [Nat.add_comm]
  exact (h.glue n i).2.2.symm

theorem Route.aligned (h : Route u p a) (k : Nat) :
    Aligned (u 0) (u k) (tick p k) := by
  induction k with
  | zero => intro n;rw [tick_zero,Nat.zero_add]
  | succ k ih =>
    intro n
    rw [tick_succ,Nat.add_assoc,ih,h.linked k]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.glue
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.linked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.aligned
