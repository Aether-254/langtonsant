import EightVerified
import SealCrown

/-!
# One observed set for each canonical phase

Anchor the start of the canonical block at the origin. At offset i
observe just (a) the stripes through the incoming edge, (b) the
remaining reads in the current block, and (c) the next live stencil.
The current head is not itself an input.
-/
namespace LangtonsAnt.Pigment.Dial
open Palette BoardTrace Fourteen Seal
set_option maxHeartbeats 0
variable {p : Point} {s : State} {i : Fin 104}

def pose (i : Fin 104) : Point × Direction := puppet i.val
def point (i : Fin 104) := (pose i).1
def dir (i : Fin 104) := (pose i).2

def center (i : Fin 104) : Point :=
  (2*(point i).1 - (move (0,0) (dir i)).1, 2*(point i).2 - (move (0,0) (dir i)).2)

def pair (m x : Int) : Prop := x=m/2 ∨ x=(m+1)/2

def Stripes (i : Fin 104) (p : Point) : Prop :=
  pair (center i).1 p.1 ∨ pair (-(center i).2) (-p.2)

def Remaining (i : Fin 104) (p : Point) : Prop :=
  ∃ j : Fin 104, i.val≤j.val ∧ point j=p

def Active (i : Fin 104) (p : Point) : Prop :=
  Stripes i p ∨ Remaining i p ∨ SeedLive 2 (-2) p

instance (i : Fin 104) (p : Point) : Decidable (Active i p) := by
  unfold Active Stripes Remaining pair SeedLive
  infer_instance

def Region (p : Point) : Prop := -6≤p.1 ∧ -2≤weight p ∧ weight p≤8

structure Fresh (i : Fin 104) (s : State) : Prop where
  west : s.pos.1< -1
  north : 4<s.pos.2
  white : ∀ p, Stripes i p → s.board p=false

theorem limits (i : Fin 104) :
    0≤(point i).1 ∧ (point i).1≤7 ∧ -3≤(point i).2 ∧ (point i).2≤3 :=
  Eight.Verified.footprint i

theorem stripe_x {X : Int} (h : pair (center i).1 X) : -1≤X ∧ X≤8 := by
  have b := limits i
  unfold pair center at h
  cases e : dir i <;> simp only [e,move] at h <;> omega

theorem stripe_y {Y : Int} (h : pair (-(center i).2) Y) : -4≤Y ∧ Y≤4 := by
  have b := limits i
  unfold pair center at h
  cases e : dir i <;> simp only [e,move] at h <;> omega

theorem placed (h : Track s) (start : s.pos=(0,0)) (k : Nat) :
    (run s k).pos=(puppet k).1 ∧ (run s k).dir=(puppet k).2 := by
  have e := h.follows k
  rwa [start,zero_addPoint] at e

theorem point_live (i : Fin 104) : SeedLive 0 (-2) (point i) := by
  obtain ⟨u,e,t⟩ := reference (0,0)
  have r := seed_stays t.heading t.matches i.val
  rw [(placed t e _).1,e] at r
  exact r

theorem in_scope (a : Active i p) : Region p ∨
    (Stripes i p ∧ ¬(-2≤weight p ∧ weight p≤8)) := by
  rcases a with str|⟨j,_,rfl⟩|l
  · by_cases band : -2≤weight p ∧ weight p≤8
    · left
      refine ⟨?_,band⟩
      rcases str with x|y
      · have k := stripe_x x;omega
      have k := stripe_y y
      unfold weight at band;omega
    exact Or.inr ⟨str,band⟩
  · obtain ⟨x,l,u,_⟩ := point_live j
    exact Or.inl ⟨by omega,l,by omega⟩
  obtain ⟨x,l,u,_⟩ := l
  exact Or.inl ⟨by omega,l,by omega⟩

theorem full (s : State) (h : Track s) (e : s.pos=(0,0)) (i : Fin 104) :
    (run s i.val).pos=point i ∧ (run s i.val).dir=dir i ∧ middle (run s i.val)=center i := by
  obtain ⟨p,d⟩ := placed h e i.val
  exact ⟨p,d,by unfold middle;rw [p,d];rfl⟩

#print axioms limits
#print axioms point_live
#print axioms in_scope
#print axioms full
end LangtonsAnt.Pigment.Dial
