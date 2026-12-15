import PulseWindows

/-!
# Quarter-turns of the record signal

A view carries the fixed initial enclosure. Its coordinate projections
are the x-axis in this frame and the x-axis after one clockwise turn.
The record indicator and the ink premise survive that turn exactly.
-/
namespace LangtonsAnt.FinitePassage.Pulse
open Span

structure View where
  s : State
  a : Int
  b : Int
  c : Int
  d : Int

namespace View
variable (v : View)

def Legit : Prop := InkRectangle v.s v.a v.b v.c v.d

def yaw : View := ⟨rotateState .east v.s,v.c,v.d,-v.b,-v.a⟩

def x (n : Nat) : Int := (run v.s n).pos.1
def lo (n : Nat) : Int := westEnd v.s v.a n
def hi (n : Nat) : Int := eastEnd v.s v.b n
def spanX (n : Nat) : Nat := width v.s v.a v.b n

def facing (t : Nat) : Direction := (run v.s (t+1)).dir

def crosses (t : Nat) : Prop := v.x (t+1)<v.lo t ∨ v.hi t<v.x (t+1)
def front (t : Nat) : Prop := record v.s v.a v.b v.c v.d t=true

def wide (t : Nat) : Prop := 21≤v.spanX t ∧ 21≤v.yaw.spanX t

theorem yaw_legit (h : v.Legit) : v.yaw.Legit := by
  intro p hp
  have hx := h (rotatePoint .west p) hp
  change (v.a≤ -p.2 ∧ -p.2≤v.b) ∧ (v.c≤p.1 ∧ p.1≤v.d) at hx
  change (v.c≤p.1 ∧ p.1≤v.d) ∧ (-v.b≤p.2 ∧ p.2≤ -v.a)
  omega

theorem yaw_x (t : Nat) : v.yaw.x t=(run v.s t).pos.2 := by
  unfold x yaw
  dsimp only;rw [rotate_run];rfl

theorem yaw_facing (t : Nat) : v.yaw.facing t=(v.facing t).right := by
  unfold facing yaw;dsimp only;rw [rotate_run];rfl

theorem half_x (t : Nat) : v.yaw.yaw.x t= -v.x t := by
  unfold x yaw;dsimp only;rw [rotate_run,rotate_run];rfl

theorem half_lo (t : Nat) : v.yaw.yaw.lo t= -v.hi t := by
  change -edge (fun n => -v.yaw.yaw.x n) (- -v.b) t= -edge v.x v.b t
  simp [half_x]

theorem half_hi (t : Nat) : v.yaw.yaw.hi t= -v.lo t := by
  change edge v.yaw.yaw.x (-v.a) t= - -edge (fun n => -v.x n) (-v.a) t
  rw [show v.yaw.yaw.x=(fun n => -v.x n) from funext (v.half_x),Int.neg_neg]

theorem half_spanX (t : Nat) : v.yaw.yaw.spanX t=v.spanX t := by
  change (v.yaw.yaw.hi t-v.yaw.yaw.lo t).toNat=(v.hi t-v.lo t).toNat
  rw [half_lo,half_hi];omega

theorem yaw_wide {t : Nat} (h : v.wide t) : v.yaw.wide t :=
  ⟨h.2,by rw [half_spanX];exact h.1⟩

theorem wide_mono {t u : Nat} (h : v.wide t) (ht : t≤u) : v.wide u :=
  ⟨Nat.le_trans h.1 (width_mono _ _ _ ht),Nat.le_trans h.2 (width_mono _ _ _ ht)⟩

theorem front_iff (t : Nat) : v.front t ↔ v.crosses t ∨ v.yaw.crosses t := by
  simp only [front,record,Bool.or_eq_true,newColumn,decide_eq_true_eq];rfl

theorem yaw_front (t : Nat) : v.yaw.front t ↔ v.front t := by
  rw [front_iff,front_iff]
  unfold crosses
  rw [half_lo,half_hi,half_x]
  omega

theorem head_in (t : Nat) : v.lo t≤v.x t ∧ v.x t≤v.hi t := head _ _ _ _

theorem nested {i j : Nat} (h : i≤j) : v.lo j≤v.lo i ∧ v.hi i≤v.hi j :=
  edges_mono _ _ _ h

theorem span_eq (t : Nat) : v.spanX t=(v.hi t-v.lo t).toNat := rfl

theorem edge_step (t : Nat) :
    v.lo (t+1)=min (v.lo t) (v.x (t+1)) ∧
    v.hi (t+1)=max (v.hi t) (v.x (t+1)) := by
  unfold lo hi westEnd eastEnd x
  rw [edge,edge];omega

end View
end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.View.yaw_legit
#print axioms LangtonsAnt.FinitePassage.Pulse.View.yaw_front
#print axioms LangtonsAnt.FinitePassage.Pulse.View.yaw_wide
