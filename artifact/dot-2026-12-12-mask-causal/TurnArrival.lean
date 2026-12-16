import TurnWidth

/-!
# Recovering each incoming turn from its strict past and the east arrival
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

def eastBit (d : Direction) : Bool := decide (turn true d=.east)

theorem recovers_east {d : Direction} {b : Bool} (h : turn b d=.east) :
    eastBit d=b := by
  cases b <;> cases d <;> first | rfl | contradiction

theorem unique_east {d : Direction} {b c : Bool}
    (h : turn b d=.east) (k : turn c d=.east) : b=c :=
  (recovers_east h).symm.trans (recovers_east k)

variable {p a n i : Nat} {s t : State}

theorem east_post (h : Rail s p a) (j : Nat) : (run s (tick p j)).dir=.east :=
  (h.posts j).face j (Nat.le_refl _)

theorem arrives (h : Rail s p a) (hi : i∈extras p a) :
    turn (readColor s i) (run s i).dir=.east := by
  obtain ⟨j,hj,rfl⟩ := extra_iff.mp hi
  obtain ⟨ha,hp,_⟩ := posts_fit hj
  change (step (run s (last p j))).dir=.east
  rw [←run_succ,last_pos (by omega)]
  exact east_post h _

theorem incoming (h : Rail s p a) (hi : i∈extras p a) :
    readColor s i=eastBit (run s i).dir :=
  (recovers_east (arrives h hi)).symm

theorem prefix_unique (hs : Rail s p a) (ht : Rail t p a)
    (he : ∀ i<n, i∉holesAll p a → readColor s i=readColor t i) :
    (run s n).dir=(run t n).dir ∧ ∀ i<n, readColor s i=readColor t i := by
  induction n with
  | zero => exact ⟨(east_post hs 0).trans (east_post ht 0).symm,by omega⟩
  | succ n ih =>
    obtain ⟨hd,hb⟩ := ih (fun i hi => he i (by omega))
    have hr : readColor s n=readColor t n := by
      by_cases hh : n∈holes p a
      · rw [omitted hs hh,omitted ht hh]
      by_cases hx : n∈extras p a
      · rw [incoming hs hx,incoming ht hx,hd]
      exact he n (by omega) (by simp [holesAll,hh,hx])
    refine ⟨?_,fun i hi => ?_⟩
    · rw [run_succ,run_succ]
      change turn (readColor s n) (run s n).dir=turn (readColor t n) (run t n).dir
      rw [hd,hr]
    by_cases hn : i=n
    · exact hn ▸ hr
    exact hb i (by omega)

theorem strict_past (hs : Rail s p a) (ht : Rail t p a) (hn : n∈extras p a)
    (he : ∀ i<n, i∉holesAll p a → readColor s i=readColor t i) :
    readColor s n=readColor t n := by
  rw [incoming hs hn,incoming ht hn,(prefix_unique hs ht he).1]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.recovers_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.unique_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.east_post
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.arrives
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.incoming
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.prefix_unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.strict_past
