import KiteEntry
import KiteData

/-!
# The installed three marks and the untouched old prefix

The launch line is strictly outside the *effective* old diamond of
radius L, which may be one larger than the original exit radius.
The marks occupy exactly shells L+1, L+2, L+4. In particular a white
release step, when needed, is preserved.
-/
namespace LangtonsAnt.Pigment.Kite
open Palette Dock Ledger
set_option maxHeartbeats 780000
variable {L t X : Nat} {r : Direction} {Y : Int} {p q : Point} {s : State}
  {f g : FiniteState}

theorem Entry.copied (a : Entry f.toState L t r X Y) (m : Match f g t) :
    Entry g.toState L t r X Y :=
  ⟨fun i h => by rw [(m.pose (Nat.le_of_lt h)).1];exact a.past i h,
   by rw [(m.pose (Nat.le_refl _)).1];exact a.edge,
   by rw [(m.pose (Nat.le_refl _)).2];exact a.heading,a.row,a.level⟩

theorem Entry.out (a : Entry s L t r X Y) (b : 0≤weight p) : L<size (send X r Y p) := by
  have u := support r (send X r Y p)
  rw [forward] at u
  have e := a.level
  simp only [weight,addPoint,hub] at u b
  omega

theorem Entry.marks (a : Entry s L t r X Y) :
    (patch starter X r Y).map size=[L+1,L+2,L+4] := by
  have b := a.level
  have c := a.row
  have e (p : Point) : size (send X r Y p)=size (addPoint (hub X Y) p) := by
    rw [←invariant r (send X r Y p),forward]
  simp only [patch,starter,List.map_cons,List.map_nil,e,List.cons.injEq]
  simp [size,addPoint,hub]
  omega

theorem Entry.outside (a : Entry s L t r X Y) (h : p∈patch starter X r Y) :
    L<size p := by
  have u := List.mem_map_of_mem (f:=size) h
  rw [a.marks] at u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  omega

theorem unique (X : Nat) (r : Direction) (Y : Int) : (patch starter X r Y).Nodup := by
  have e : starter.black.Nodup := by decide
  apply e.map
  exact fun _ _ z m => z (recover m)

theorem vacant (a : 2*radius f≤L) (h : L<size p) : p∉f.black := by
  intro e
  have q := Graft.in_box (Nat.le_refl _) e
  have u := (compare p).2
  omega

theorem Entry.added (a : Entry f.toState L t r X Y) (b : 2*radius f≤L)
    (d : f.black.Nodup) : (attach f starter X r Y).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,unique ..,?_⟩
  exact fun _ y _ q e => vacant b (a.outside q) (e.symm ▸ y)

theorem Entry.kept (a : Entry f.toState L t r X Y) :
    Match f (attach f starter X r Y) t := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(attach f starter X r Y).toState) (t:=f.toState) rfl rfl).mpr
  intro i h
  apply decide_eq_decide.mpr
  rw [attach,List.mem_append]
  exact or_iff_left_of_imp fun b => (Nat.not_lt_of_ge (a.past i h) (a.outside b)).elim

theorem Entry.start (a : Entry f.toState L t r X Y) (b : 2*radius f≤L)
    (h : 0≤weight p) :
    (run (attach f starter X r Y).toState t).board (send X r Y p)=starter.toState.board p := by
  have c := a.copied a.kept
  have e : ∀ j<t, (run (attach f starter X r Y).toState j).pos≠send X r Y p := by
    intro j k v
    have u := c.past j k
    rw [v] at u
    exact Nat.not_lt_of_ge u (a.out h)
  rw [board_unchanged_of_avoids _ _ _ e]
  apply decide_eq_decide.mpr
  rw [attach,List.mem_append,present]
  simp [vacant b (a.out h)]

#print axioms Entry.copied
#print axioms Entry.out
#print axioms Entry.marks
#print axioms Entry.added
#print axioms Entry.kept
#print axioms Entry.start
end LangtonsAnt.Pigment.Kite
