import TillerSeven

/-!
# A finite histogram trigger at all sufficiently fresh records

Each firing yields explicit two-site initial edits. Cofinal firing
is a sufficient condition for arbitrary-distance completion. The
converse obstruction is necessary only.
-/
namespace LangtonsAnt.Pigment.Tiller
open Palette Sluice
open Inlet (Record)
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

def Frequent (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Pass (profile s t r o)

theorem options (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o)
    (h : Pass (profile f.toState t r o)) (n : N≤t+1) (a : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 ∨
      Dock.Extension f (Harbor.edited f r o) N R 2 ∨
      Dock.Extension f (Skiff.edit f r o) N R 2 := by
  rcases (fires z b).mp h with v|v|v
  · exact .inl (z.install (by omega) v (by omega) (by omega))
  · exact .inr (.inl (Harbor.install z (by omega) v n a))
  have x : Skiff.High f t r o := ⟨z,b⟩
  exact .inr (.inr (x.install (x.exact_tape.mpr v) (by omega) (by omega)))

theorem Frequent.direct (h : Frequent f.toState) : Quay.Direct f 2 := by
  intro N R
  obtain ⟨t,r,o,a,z,u⟩ := h (2*Graft.radiusFor f N R+3)
  unfold Graft.radiusFor at a
  have p := Graft.dist f.toState t
  rw [z.endAt] at p
  change norm o≤norm f.pos+t at p
  have v := Bight.bounded r o
  rcases options (N:=N) (R:=R) z (by omega) u (by omega) (by omega) with e|e|e
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  exact ⟨_,e⟩

theorem Frequent.crest (h : Frequent f.toState) (a : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+2 := h.direct.bound a

theorem failure (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      Toll (profile f.toState t r o) := by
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
  exact ⟨k+2*radius f+3,fun t r o h z => must_pay z (by omega) (u t r o (by omega) z)⟩

theorem sparse (h : ∀ K : Nat, ∃ t r o,
    (K:Int)<Bight.level r o ∧ Record f.toState t r o ∧ ¬Seven (profile f.toState t r o)) :
    Quay.Direct f 2 := by
  apply Classical.byContradiction
  intro b
  obtain ⟨k,w⟩ := failure b
  obtain ⟨t,r,o,a,z,m⟩ := h k
  exact m (w t r o a z).amount

#print axioms options
#print axioms Frequent.direct
#print axioms Frequent.crest
#print axioms failure
#print axioms sparse
end LangtonsAnt.Pigment.Tiller
