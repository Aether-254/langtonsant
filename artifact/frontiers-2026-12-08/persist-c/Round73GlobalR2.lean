import Round72Rank2Unified

/-!
R73 closes R2' for forever confinement, for arbitrary initial boards.
The existing LangtonsAnt.escapes_finite_set_after already proves the global
escape theorem without FiniteSupport. Its proof uses a maximal recurrent
corner, invariant entry-axis parity, and the contradiction between forced
constant color and flipping at successive visits.

All three frame predicates enumerate finite sets, regardless of topology.
Consequently Round72.Rank2ConfinedCore has no inhabitants. Multiplicity
corollaries under forever confinement are vacuous; they do NOT establish
finite-prefix bounds, permanent departure, or the highway conjecture.
In particular the contrary prose in R70/R71 about possible confinement on
another cycle does not describe an actual Langton-ant trajectory.
-/
namespace LangtonsAnt.Round73

open LangtonsAnt
open LangtonsAnt.Round69 (Fig8 Dumbbell)

def chainCells (w : Nat -> Point) (L : Nat) : List Point :=
  (List.range (L + 1)).map w

theorem chain_mem {w : Nat -> Point} {L k : Nat} (hk : k <= L) :
    w k ∈ chainCells w L :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-- Finite containment of the frame suffices; no initial-board restriction. -/
theorem finite_frame_escapes_after (s : State) (T : Point -> Prop)
    (cells : List Point) (hcover : ∀ x, T x -> x ∈ cells) (B : Nat) :
    ∃ n, B <= n ∧ ¬ T (run s n).pos := by
  obtain ⟨n, hn, hout⟩ := escapes_finite_set_after s cells B
  exact ⟨n, hn, fun h => hout (hcover _ h)⟩

theorem fig8_escapes_after (s : State) (w1 : Nat -> Point) (L1 : Nat)
    (w2 : Nat -> Point) (L2 B : Nat) :
    ∃ n, B <= n ∧ ¬ Fig8 w1 L1 w2 L2 (run s n).pos := by
  apply finite_frame_escapes_after s _ (chainCells w1 L1 ++ chainCells w2 L2) _ B
  intro x hx
  rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact List.mem_append.mpr (Or.inl (chain_mem hk))
  · exact List.mem_append.mpr (Or.inr (chain_mem hk))

theorem dumbbell_escapes_after (s : State) (wa : Nat -> Point) (La : Nat)
    (wb : Nat -> Point) (Lb : Nat) (p : Nat -> Point) (Lp B : Nat) :
    ∃ n, B <= n ∧ ¬ Dumbbell wa La wb Lb p Lp (run s n).pos := by
  apply finite_frame_escapes_after s _
    (chainCells wa La ++ (chainCells wb Lb ++ chainCells p Lp)) _ B
  intro x hx
  rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact List.mem_append.mpr (Or.inl (chain_mem hk))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (chain_mem hk))))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (chain_mem hk))))

theorem fig8_not_forever_confined (s : State) (w1 : Nat -> Point) (L1 : Nat)
    (w2 : Nat -> Point) (L2 : Nat) :
    ¬ ∀ t, Fig8 w1 L1 w2 L2 (run s t).pos := by
  intro h
  obtain ⟨n, _, hn⟩ := fig8_escapes_after s w1 L1 w2 L2 0
  exact hn (h n)

theorem dumbbell_not_forever_confined (s : State) (wa : Nat -> Point) (La : Nat)
    (wb : Nat -> Point) (Lb : Nat) (p : Nat -> Point) (Lp : Nat) :
    ¬ ∀ t, Dumbbell wa La wb Lb p Lp (run s t).pos := by
  intro h
  obtain ⟨n, _, hn⟩ := dumbbell_escapes_after s wa La wb Lb p Lp 0
  exact hn (h n)

theorem theta_not_forever_confined (s : State) (w1 w2 : Nat -> Point)
    (L1 L2 : Nat) :
    ¬ ∀ t, Round67.Theta w1 w2 L1 L2 (run s t).pos :=
  fig8_not_forever_confined s w1 (L1 + 1) w2 (L2 + 1)

/-- R2' closure for any target arc; the confinement premise is inconsistent. -/
theorem fig8_mult_eq_zero_of_forever_confined (s : State) (N : Nat)
    {w1 w2 : Nat -> Point} {L1 L2 : Nat} (u v : Point)
    (h : ∀ t, Fig8 w1 L1 w2 L2 (run s t).pos) :
    Round62.mult s N (u, v) = 0 :=
  (fig8_not_forever_confined s w1 L1 w2 L2 h).elim

theorem dumbbell_mult_eq_zero_of_forever_confined (s : State) (N : Nat)
    {wa wb p : Nat -> Point} {La Lb Lp : Nat} (u v : Point)
    (h : ∀ t, Dumbbell wa La wb Lb p Lp (run s t).pos) :
    Round62.mult s N (u, v) = 0 :=
  (dumbbell_not_forever_confined s wa La wb Lb p Lp h).elim

/-- All constructors of the R72 wrapper contain impossible confinement. -/
theorem rank2_core_data_false {s : State} {N : Nat} {kind : Round72.Rank2Kind}
    {u v : Point} (data : Round72.Rank2CoreData s N kind u v) : False := by
  cases data with
  | theta u v w1 w2 L1 L2 h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
      hdeg_u hdeg_v hchain1 hchain2 hcross hE hconf =>
      exact theta_not_forever_confined s w1 w2 L1 L2 hconf
  | fig8 w1 L1 w2 L2 i hfr hinj hi hiL hconf =>
      exact fig8_not_forever_confined s w1 L1 w2 L2 hconf
  | dumbbell wa La wb Lb p Lp i hfr hinj hi hiL hconf =>
      exact dumbbell_not_forever_confined s wa La wb Lb p Lp hconf

theorem rank2_confined_core_false (C : Round72.Rank2ConfinedCore) : False :=
  rank2_core_data_false C.data

theorem rank2_forever_confined_mult_eq_zero (C : Round72.Rank2ConfinedCore) :
    Round62.mult C.s C.N (C.u, C.v) = 0 :=
  (rank2_confined_core_false C).elim

theorem rank2_forever_confined_mult_le_two (C : Round72.Rank2ConfinedCore) :
    Round62.mult C.s C.N (C.u, C.v) <= 2 :=
  (rank2_confined_core_false C).elim

end LangtonsAnt.Round73

#print axioms LangtonsAnt.escapes_finite_set
#print axioms LangtonsAnt.escapes_finite_set_after
#print axioms LangtonsAnt.Round73.chain_mem
#print axioms LangtonsAnt.Round73.finite_frame_escapes_after
#print axioms LangtonsAnt.Round73.fig8_escapes_after
#print axioms LangtonsAnt.Round73.dumbbell_escapes_after
#print axioms LangtonsAnt.Round73.fig8_not_forever_confined
#print axioms LangtonsAnt.Round73.dumbbell_not_forever_confined
#print axioms LangtonsAnt.Round73.theta_not_forever_confined
#print axioms LangtonsAnt.Round73.fig8_mult_eq_zero_of_forever_confined
#print axioms LangtonsAnt.Round73.dumbbell_mult_eq_zero_of_forever_confined
#print axioms LangtonsAnt.Round73.rank2_core_data_false
#print axioms LangtonsAnt.Round73.rank2_confined_core_false
#print axioms LangtonsAnt.Round73.rank2_forever_confined_mult_eq_zero
#print axioms LangtonsAnt.Round73.rank2_forever_confined_mult_le_two
