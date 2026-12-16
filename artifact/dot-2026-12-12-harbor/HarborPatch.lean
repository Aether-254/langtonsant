import HarborPath

/-!
# Two additions at a pivot

The old pivot is already black. Our two translated marks
are on the strictly forward side and do not affect the past.
-/
namespace LangtonsAnt.Pigment.Harbor
open Palette Ledger
open Bight (level shifted bounded view view_bit absent)
open Buoy (place place_inj)
open Sill (Hinge On rim)
set_option maxHeartbeats 830000
variable {f g : FiniteState} {r : Direction} {o p : Point} {T i R : Nat}

def patch (r : Direction) (o : Point) := pair.map (place r o)
def add (f : FiniteState) (r : Direction) (o : Point) := {f with black:=f.black++patch r o}

theorem here : place r o p∈patch r o ↔ p∈pair := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := List.mem_map.mp h
    exact place_inj e ▸ m
  exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem unique (r : Direction) (o : Point) : (patch r o).Nodup := by
  have h : pair.Nodup := by decide
  apply h.map
  exact fun _ _ d e => d (place_inj e)

theorem beyond (h : p∈patch r o) : Bight.level r o<Bight.level r p := by
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
  have a : 0<weight q := by
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  rw [shifted];omega

theorem outer (h : p∈patch r o) (a : 2*(R:Int)≤Bight.level r o) : R<norm p := by
  have l := beyond h
  have u := bounded r p
  omega

theorem distinct (b : 2*(radius f:Int)<Bight.level r o) (d : f.black.Nodup) :
    (add f r o).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,unique ..,?_⟩
  exact fun _ y _ q e => absent b (Int.le_of_lt (beyond q)) (e.symm ▸ y)

theorem same (z : Hinge f T r o) : Match f (add f r o) T := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(add f r o).toState) (t:=f.toState) rfl rfl).mpr
  intro i l
  apply decide_eq_decide.mpr
  rw [add,List.mem_append]
  exact or_iff_left_of_imp fun h => (Int.not_lt_of_ge (z.past i l) (beyond h)).elim

theorem copied (z : Hinge f T r o) :
    (view r o (add f r o).toState T).pos=(0,0) ∧
    (view r o (add f r o).toState T).dir=.east := by
  obtain ⟨x,d⟩ := (same z).pose (Nat.le_refl _)
  have h := And.intro z.origin z.facing
  simp only [view,normalize,rotateState,translate,x,d] at h ⊢
  exact h

theorem front (z : Hinge f T r o) (b : 2*(radius f:Int)<Bight.level r o)
    (a : 0<weight p) :
    (view r o (add f r o).toState T).board p=starter.toState.board p := by
  have u : Bight.level r o<Bight.level r (place r o p) := by rw [shifted];omega
  have h : ∀ i<T, (run (add f r o).toState i).pos≠place r o p := by
    intro i l q
    rw [((same z).pose (Nat.le_of_lt l)).1] at q
    have w := z.past i l
    rw [q] at w;omega
  rw [view_bit,board_unchanged_of_avoids _ _ _ h]
  change _=decide (p∈(0,0)::pair)
  apply decide_eq_decide.mpr
  have d : p≠(0,0) := by intro e;rw [e] at a;contradiction
  rw [add,List.mem_append,here,List.mem_cons]
  simp [d,absent b (Int.le_of_lt u)]

theorem line (z : Hinge f T r o) (x : Int) :
    (view r o (add f r o).toState T).board (On x)=
    (view r o f.toState T).board (On x) := by
  rw [view_bit,view_bit,(Fuse.route (s:=(add f r o).toState) (t:=f.toState)
    rfl rfl (same z).reads).2.2]
  apply decide_eq_decide.mpr
  rw [add,List.mem_append]
  apply or_iff_left_of_imp
  intro h
  have v := beyond h
  rw [shifted,rim] at v;omega


#print axioms here
#print axioms unique
#print axioms beyond
#print axioms outer
#print axioms distinct
#print axioms same
#print axioms copied
#print axioms front
#print axioms line
end LangtonsAnt.Pigment.Harbor
