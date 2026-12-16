import SkiffFrame

/-!
# Transfer to the original pose

Both edits lie on level H+2. The original head has never touched
either site by the time of the height-H record.
-/
namespace LangtonsAnt.Pigment.Skiff
open Sluice Inlet Palette Ledger
open Buoy (place place_inj)
open Bight (view view_bit shifted)
set_option maxHeartbeats 830000
variable {f : FiniteState} {r : Direction} {p o : Point} {t : Nat}

def patch (r : Direction) (o : Point) := pair.map (place r o)
def edit (f : FiniteState) (r : Direction) (o : Point) := {f with black:=f.black++patch r o}
def localState (f : FiniteState) (t : Nat) (r : Direction) (o : Point) :=
  view r o (edit f r o).toState t

structure High (f : FiniteState) (t : Nat) (r : Direction) (o : Point) : Prop where
  record : Record f.toState t r o
  margin : 2*(radius f:Int)+3<Bight.level r o

theorem inside : place r o p∈patch r o ↔ p∈pair := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := List.mem_map.mp h
    exact place_inj e ▸ m
  exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem unique (r : Direction) (o : Point) : (patch r o).Nodup := by
  have h : pair.Nodup := by decide
  apply h.map
  exact fun _ _ d e => d (place_inj e)

theorem level (h : p∈patch r o) : Bight.level r p=Bight.level r o+2 := by
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
  rw [shifted,high m]

theorem High.unused (z : High f t r o) (h : p∈patch r o) : p∉f.black := by
  have b := z.margin
  exact Bight.absent (by omega : 2*(radius f:Int)<Bight.level r o) (by rw [level h];omega)

theorem High.unique (z : High f t r o) (d : f.black.Nodup) : (edit f r o).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,Skiff.unique ..,?_⟩
  exact fun _ y _ q e => z.unused q (e ▸ y)

theorem High.same (z : High f t r o) : Match f (edit f r o) t := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(edit f r o).toState) (t:=f.toState) rfl rfl).mpr
  intro i l
  apply decide_eq_decide.mpr
  rw [edit,List.mem_append]
  apply or_iff_left_of_imp
  intro h
  have v := z.record.past i l
  rw [level h] at v;omega

theorem High.kept (z : High f t r o) (m : p∈rear) :
    (localState f t r o).board p=(view r o f.toState t).board p := by
  rw [localState,view_bit,view_bit,(Fuse.route (s:=(edit f r o).toState) (t:=f.toState)
    rfl rfl z.same.reads).2.2]
  apply decide_eq_decide.mpr
  rw [edit,List.mem_append,inside]
  exact or_iff_left_of_imp fun h => by have u := low m;have v := high h;omega

theorem High.frame (z : High f t r o) : Frame (localState f t r o) := by
  have b := z.margin
  have a := z.record.arrival (by omega)
  obtain ⟨x,d⟩ := z.same.pose (Nat.le_refl _)
  have p := a.origin
  have q := a.east
  rw [normalize_run] at p q
  refine ⟨?_,?_,?_⟩
  · simp only [localState,view,normalize,rotateState,translate,x] at p ⊢;exact p
  · simp only [localState,view,normalize,rotateState,translate,d] at q ⊢;exact q
  intro u h
  have y : Bight.level r o≤Bight.level r (place r o u) := by rw [shifted];omega
  rw [localState,view_bit,cold h,board_unchanged_of_avoids]
  · apply decide_eq_decide.mpr
    have w := Bight.absent (f:=f) (by omega) y
    rw [edit,List.mem_append,inside]
    exact or_iff_right_of_imp fun m => (w m).elim
  intro i l e
  rw [(z.same.pose (Nat.le_of_lt l)).1] at e
  have v := z.record.past i l
  rw [e] at v;omega

theorem High.original (z : High f t r o) :
    Need (profile f.toState t r o) ↔ Rear (view r o f.toState t).board := by
  obtain ⟨n,rfl,e⟩ := fresh z.record z.margin
  rw [normalized,view,←normalize_run,colors e]

theorem High.criterion (z : High f t r o) (v : Probe) :
    Need (profile f.toState t r o) ↔ Echo (localState f t r o) := by
  rw [z.original,rear_iff v z.frame,exact_colors,exact_colors]
  constructor
  · intro h p m;rw [z.kept m];exact h p m
  intro h p m;rw [←z.kept m];exact h p m

#print axioms inside
#print axioms unique
#print axioms level
#print axioms High.unused
#print axioms High.unique
#print axioms High.same
#print axioms High.kept
#print axioms High.frame
#print axioms High.original
#print axioms High.criterion
end LangtonsAnt.Pigment.Skiff
