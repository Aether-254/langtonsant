import FuseTranslation

/-!
# Protecting the future half-plane of the incoming heading

A protected trajectory never queries a cell strictly behind the
line through its launch site perpendicular to its incoming direction.
Protection is invariant under initial translation and rotation;
at a canonical phase it is characterized by the entire future zone.
-/
namespace LangtonsAnt.Pigment.Dock
open Dial Fuse
set_option maxHeartbeats 750000
variable {s t : State} {i : Fin 104}

def eastify (d : Direction) := (inverseRotation d).right
def along (d : Direction) (p : Point) := (rotatePoint (eastify d) p).1

theorem aims (d : Direction) : rotateDir (eastify d) d=.east := by
  cases d <;> rfl

def Protected (s : State) :=
  ∀ k, along s.dir s.pos≤along s.dir (run s k).pos

def Docked (i : Fin 104) :=
  ∀ p, Zone i.val p → along (dir i) (point i)≤along (dir i) p

def align (s : State) :=
  translate (negPoint (rotatePoint (eastify s.dir) s.pos)) (rotateState (eastify s.dir) s)

theorem aligned (s : State) : (align s).pos=(0,0) ∧ (align s).dir=.east := by
  refine ⟨?_,aims s.dir⟩
  apply Prod.ext <;> simp only [align,translate,rotateState,negPoint,addPoint] <;> omega

theorem aligned_x (s : State) (k : Nat) :
    (run (align s) k).pos.1=along s.dir (run s k).pos-along s.dir s.pos := by
  rw [align,translate_run,rotate_run]
  simp only [translate,rotateState,along,negPoint,addPoint]
  omega

theorem aligned_color (s : State) (k : Nat) : readColor (align s) k=readColor s k := by
  rw [align,translate_readColor,rotate_readColor]

theorem preserve (p : ∀ k, readColor s k=readColor t k) :
    Protected s ↔ Protected t := by
  have a (k : Nat) : Same (align s) (align t) k := by
    intro j _
    rw [aligned_color,aligned_color,p]
  have e (k : Nat) := (route ((aligned s).1.trans (aligned t).1.symm)
    ((aligned s).2.trans (aligned t).2.symm) (a k)).1
  have q (k : Nat) : along s.dir (run s k).pos-along s.dir s.pos =
      along t.dir (run t k).pos-along t.dir t.pos := by
    rw [←aligned_x,←aligned_x,e]
  exact ⟨fun h k => by have := q k;have := h k;omega,
    fun h k => by have := q k;have := h k;omega⟩

theorem face_docked (i : Fin 104) : Protected (face i) ↔ Docked i := by
  rw [Protected,(face_pose i).1,(face_pose i).2.1]
  constructor
  · intro h p t
    obtain ⟨k,rfl⟩ := zone_iff.mp t
    exact h k
  exact fun h k => h _ (zone_visited i k)

theorem signal (h : Signal s i) : Protected s ↔ Docked i := by
  rw [←face_docked]
  apply preserve
  intro k
  rw [h]
  unfold readColor
  rw [face,←run_add]
  exact (root_track.reads _).symm

#print axioms aims
#print axioms aligned
#print axioms aligned_x
#print axioms preserve
#print axioms face_docked
#print axioms signal
end LangtonsAnt.Pigment.Dock
