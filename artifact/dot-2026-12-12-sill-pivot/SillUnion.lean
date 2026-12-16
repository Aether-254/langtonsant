import SillPivot
import SillData

/-!
# Two complementary release tests

A record can launch via either its earlier neighboring witness
(INLET) or its clear pivot line. Both are tests on the original
head positions. No claim is made that they are exhaustive.
-/
namespace LangtonsAnt.Pigment.Sill
open Palette Bight Inlet
open Buoy (place)
set_option maxHeartbeats 830000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

theorem exact_boundary (x : Int) :
    (∃ k, (run Kite.starter.toState k).pos=On x) ↔ x=0 ∨ Need x :=
  footprint checked x

theorem exact_pivot (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Echo (Bight.add f r (pivot r o)) (t-2) r (pivot r o) ↔ Vacant f.toState t r o :=
  receipt checked z b

theorem immediate (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) (u : Vacant f.toState t r o)
    (n : N+2≤t) (a : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (Bight.add f r (pivot r o)) N R 2 :=
  (prior z b).extension ((exact_pivot z b).mpr u) (by rw [pivot_height];omega)
    (by omega) (by rw [pivot_height];omega)

theorem options (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) (u : Seen f.toState t r o ∨ Vacant f.toState t r o)
    (n : N+2≤t) (a : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 ∨
      Dock.Extension f (Bight.add f r (pivot r o)) N R 2 := by
  rcases u with h|h
  · exact .inl (z.install b h (by omega) (by omega))
  exact .inr (immediate z b h n a)

def Frequent (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ (Seen s t r o ∨ Vacant s t r o)

theorem Frequent.direct (h : Frequent f.toState) : Quay.Direct f 2 := by
  intro N R
  obtain ⟨t,r,o,a,z,u⟩ := h (2*Graft.radiusFor f (N+2) R+2)
  unfold Graft.radiusFor at a
  have p := Graft.dist f.toState t
  rw [z.endAt] at p
  change norm o≤norm f.pos+t at p
  have v := Bight.bounded r o
  rcases options (N:=N) (R:=R) z (by omega) u (by omega) (by omega) with e|e
  · exact ⟨_,e⟩
  exact ⟨_,e⟩

theorem Frequent.crest (h : Frequent f.toState) (a : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+2 := h.direct.bound a

theorem obstruction (h : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      (∀ i<t, (run f.toState i).pos=place r o (-2,0) → i+4=t) ∧
      ∃ x, Need x ∧ ∃ j, j+2<t ∧ (run f.toState j).pos=place r o (cell x) := by
  obtain ⟨L,p⟩ := Inlet.exclusion h
  have a : ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      ¬Vacant f.toState t r o := by
    apply Classical.byContradiction
    intro q
    apply h
    apply Frequent.direct
    intro K
    apply Classical.byContradiction
    intro w
    exact q ⟨K,fun t r o e z v => w ⟨t,r,o,e,z,.inr v⟩⟩
  obtain ⟨K,b⟩ := a
  refine ⟨K+L,?_⟩
  intro t r o l z
  refine ⟨p t r o (by omega) z,?_⟩
  apply Classical.byContradiction
  intro v
  exact b t r o (by omega) z (fun x y j u e => v ⟨x,y,j,u,e⟩)

#print axioms exact_boundary
#print axioms exact_pivot
#print axioms immediate
#print axioms options
#print axioms Frequent.direct
#print axioms Frequent.crest
#print axioms obstruction
end LangtonsAnt.Pigment.Sill
