import QuayReserve

/-!
# Everything outside the stationary part can be pushed arbitrarily far

Each further fixed point is excluded once the required common
prefix is sufficiently long. Take a maximum over a finite square;
no subsequential convergence of the head path is needed.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger Palette
set_option maxHeartbeats 740000
variable {f g : FiniteState} {ps : List Point} {c n m : Nat}

theorem Fits.short (a : Fits f c ps n g) (b : m≤n) : Fits f c ps m g :=
  ⟨a.live,a.num,⟨a.same.pos,a.same.dir,shorten a.same.reads b⟩,a.road,a.contains⟩

theorem Fits.more (a : Fits f c ps n g) {p : Point} (u : p∈g.black) :
    Fits f c (p::ps) n g := by
  refine ⟨a.live,a.num,a.same,a.road,?_⟩
  intro q h
  rcases List.mem_append.mp h with b|w
  · exact a.contains (List.mem_append_left _ b)
  rcases List.mem_cons.mp w with rfl|w
  · exact u
  exact a.contains (List.mem_append_right _ w)

theorem Maximal.point (a : Maximal f c ps) (p : Point) :
    ∃ i, ∀ g, Fits f c ps i g → p∈g.black → p∈f.black++ps := by
  by_cases v : p∈f.black++ps
  · exact ⟨0,fun _ _ _ => v⟩
  apply Classical.byContradiction
  intro z
  apply a.stop p v
  refine ⟨extra a.distinct v,?_⟩
  intro i
  apply Classical.byContradiction
  intro w
  exact z ⟨i,fun g h u => (w ⟨g,h.more u⟩).elim⟩

theorem Maximal.finite (a : Maximal f c ps) (qs : List Point) :
    ∃ j, ∀ g, Fits f c ps j g → ∀ p∈qs, p∈g.black → p∈f.black++ps := by
  induction qs with
  | nil => exact ⟨0,by simp⟩
  | cons p qs ih =>
    obtain ⟨i,u⟩ := a.point p
    obtain ⟨j,v⟩ := ih
    refine ⟨i+j,?_⟩
    intro g h q b
    rcases List.mem_cons.mp b with rfl|b
    · exact u g (h.short (by omega))
    exact v g (h.short (by omega)) q b

theorem square (R : Nat) : ∃ qs : List Point, ∀ p, norm p≤R → p∈qs := by
  let axis := (List.range (2*R+1)).map fun i : Nat => (i:Int)-R
  have inside (z : Int) (u : z.natAbs≤R) : z∈axis :=
    List.mem_map.mpr ⟨(z+R).toNat,List.mem_range.mpr (by omega),by omega⟩
  refine ⟨axis.flatMap fun a => axis.map fun b => (a,b),?_⟩
  intro p h
  unfold norm at h
  exact List.mem_flatMap.mpr ⟨_,inside p.1 (by omega),
    List.mem_map.mpr ⟨_,inside p.2 (by omega),rfl⟩⟩

theorem Maximal.far (a : Maximal f c ps) (N R : Nat) :
    ∃ g, Fits f c ps N g ∧ ∀ p∈g.black, p∉f.black++ps → R<norm p := by
  obtain ⟨qs,t⟩ := square R
  obtain ⟨i,u⟩ := a.finite qs
  obtain ⟨g,v⟩ := a.choose (N+i)
  refine ⟨g,v.short (by omega),?_⟩
  intro p m b
  exact Nat.lt_of_not_ge fun l => b (u g (v.short (by omega)) p (t p l) m)

#print axioms Fits.more
#print axioms Maximal.point
#print axioms Maximal.finite
#print axioms square
#print axioms Maximal.far
end LangtonsAnt.Pigment.Quay
