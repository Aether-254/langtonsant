import RunWalk

/-!
# The parity cutoff and phase check lose no accepted first return
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

open Punch.Bright

def graph (m : List Bool) (z : Nat) :=
  if m.contains true && allowed m 0 && allowed m 1 then
    match chase (advance m) z (book.ceiling m) z with
    | none => none
    | some k =>
      if seen (boxed (ticket m z)) m (anchor m) (tick (half m.length) k)
      then some k else none
  else none

variable {l m : List Bool} {k z j : Nat}

theorem tested : graph m z=some k ↔ Accept m z k ∧ k≤book.ceiling m := by
  unfold graph
  split
  · next hh =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hh
    cases hc : chase (advance m) z (book.ceiling m) z with
    | none =>
      constructor
      · intro h;contradiction
      rintro ⟨⟨hk,_⟩,hn⟩
      have he : chase (advance m) z (book.ceiling m) z=some k := chase_iff.mpr ⟨hn,hk⟩
      rw [hc] at he;contradiction
    | some j =>
      obtain ⟨hj,hu⟩ := chase_iff.mp hc
      constructor
      · intro h
        dsimp only at h
        split at h
        · next hs =>
          obtain rfl := Option.some.inj h
          exact ⟨⟨hu,hh.1.1,hs⟩,hj⟩
        contradiction
      rintro ⟨⟨hk,_,hs⟩,hn⟩
      have he : chase (advance m) z (book.ceiling m) z=some k := chase_iff.mpr ⟨hn,hk⟩
      obtain rfl := Option.some.inj (hc.symm.trans he)
      simp [hs]
  next hh =>
    constructor
    · intro h;contradiction
    rintro ⟨h,_⟩
    obtain ⟨ht,hp,hq,_⟩ := pool_iff.mp h.pool
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at hh
    exact (hh ⟨⟨ht,hp⟩,hq⟩).elim

theorem graph_iff : graph (shrink l) z=some k ↔ Accept (shrink l) z k :=
  tested.trans ⟨And.left,fun h => ⟨h,h.bounds.2.2⟩⟩

theorem key_unique (h₁ : Accept (shrink l) z j) (h₂ : Accept (shrink l) z k) : j=k :=
  Option.some.inj ((graph_iff.mpr h₁).symm.trans (graph_iff.mpr h₂))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.tested
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.graph_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.key_unique
