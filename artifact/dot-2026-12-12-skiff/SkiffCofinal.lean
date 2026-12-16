import SkiffVerified

/-!
# Sufficient cofinal tests; necessary obstruction under global failure

The obstruction concerns every sufficiently high record. It is
not a converse: a different receiver need not pass these tests.
-/
namespace LangtonsAnt.Pigment.Skiff
open Palette Inlet Sluice
set_option maxHeartbeats 860000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

def Pass (q : Int → Nat) := Open q ∨ Need q

def Frequent (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Pass (profile s t r o)

theorem High.options (z : High f t r o) (h : Pass (profile f.toState t r o))
    (n : N+2≤t) (a : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 ∨
      Dock.Extension f (Bight.add f r (Sill.pivot r o)) N R 2 ∨
      Dock.Extension f (edit f r o) N R 2 := by
  rcases h with v|v
  · exact (release z.record z.margin v n a).imp_right Or.inl
  exact .inr (.inr (z.install v (by omega) (by omega)))

theorem Frequent.direct (h : Frequent f.toState) : Quay.Direct f 2 := by
  intro N R
  obtain ⟨t,r,o,a,z,u⟩ := h (2*Graft.radiusFor f (N+2) R+3)
  unfold Graft.radiusFor at a
  have p := Graft.dist f.toState t
  rw [z.endAt] at p
  change norm o≤norm f.pos+t at p
  have v := Bight.bounded r o
  have x : High f t r o := ⟨z,by omega⟩
  rcases x.options (N:=N) (R:=R) u (by omega) (by omega) with e|e|e
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  exact ⟨_,e⟩

theorem Frequent.crest (h : Frequent f.toState) (a : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+2 := h.direct.bound a

def Closed (q : Int → Nat) :=
  Blocked q ∧ (q 2=3 → q 3=1 → 3≤q 4)

theorem High.closed (z : High f t r o) (h : ¬Pass (profile f.toState t r o)) :
    Closed (profile f.toState t r o) := by
  refine ⟨local_blocked z.record z.margin (fun b => h (.inl b)),?_⟩
  intro a b
  exact Nat.lt_of_not_ge (fun e => h (.inr ⟨a,b,e⟩))

theorem failure (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      Closed (profile f.toState t r o) := by
  have v : ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      ¬Pass (profile f.toState t r o) := by
    apply Classical.byContradiction
    intro b
    apply a
    apply Frequent.direct
    intro K
    apply Classical.byContradiction
    intro c
    exact b ⟨K,fun t r o l z w => c ⟨t,r,o,l,z,w⟩⟩
  obtain ⟨k,u⟩ := v
  refine ⟨k+2*radius f+3,?_⟩
  intro t r o h z
  exact High.closed ⟨z,by omega⟩ (u t r o (by omega) z)

#print axioms High.options
#print axioms Frequent.direct
#print axioms Frequent.crest
#print axioms High.closed
#print axioms failure
end LangtonsAnt.Pigment.Skiff
