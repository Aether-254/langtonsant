import PowerVisits
import SlabUniform

/-!
# A cross and its four unbounded arms

The cross is the union of W consecutive columns and W consecutive
rows. Each arm is an open upper strip after rotation; any lateral
miss in that strip is outside the whole cross.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth (tally tally_mono visits_eq upper)
open Mouth.Local (outside beyond)
open Picket.Time (tally_rotation)
noncomputable section

def stripe (X : Int) (W : Nat) (x : Int) := X≤x ∧ x<X+W

def hub (X Y : Int) (W : Nat) (p : Point) := stripe X W p.1 ∧ stripe Y W p.2

def out (X Y : Int) (W : Nat) (p : Point) := ¬stripe X W p.1 ∧ ¬stripe Y W p.2

def leaks (X Y : Int) (W : Nat) := tally (out X Y W)

def base (X Y : Int) (W : Nat) : Direction → Int
  | .north => X
  | .south => 1-X-W
  | .east => Y
  | .west => 1-Y-W

def cut (X Y : Int) (W : Nat) : Direction → Int
  | .north => Y+W
  | .south => 1-Y
  | .east => 1-X
  | .west => X+W

variable {X Y : Int} {W n : Nat} {p : Point}

theorem side (hp : ¬hub X Y W p) : ∃ d, cut X Y W d ≤ (rotatePoint d p).2 := by
  by_cases h : p.1<X
  · exact ⟨.east,by simp only [cut,rotatePoint];omega⟩
  by_cases h' : X+W≤p.1
  · exact ⟨.west,h'⟩
  by_cases v : p.2<Y
  · exact ⟨.south,by simp only [cut,rotatePoint];omega⟩
  exact ⟨.north,by simp only [hub,stripe,cut,rotatePoint] at hp ⊢;omega⟩

theorem spill (X Y : Int) (W : Nat) (d : Direction) (s : State) (n : Nat) :
    outside (base X Y W d) (cut X Y W d) W (rotateState d s) n ≤ leaks X Y W s n := by
  rw [outside,tally_rotation]
  apply tally_mono
  intro p hp
  cases d <;> simp only [cut,base,rotatePoint,beyond,out,stripe] at hp ⊢ <;> omega

theorem rotate_visits (s : State) (n : Nat) (d : Direction) (p : Point) :
    visits (rotateState d s) n (rotatePoint d p) = visits s n p := by
  rw [visits,visits,visits_eq,visits_eq,tally_rotation]
  congr 1
  funext q
  exact propext ⟨fun h => by
    have := congrArg (rotatePoint (inverseRotation d)) h
    rwa [rotatePoint_inverse,rotatePoint_inverse] at this,congrArg _⟩

theorem visit_row (s : State) (n : Nat) (p : Point) :
    visits s n p ≤ tally (fun q => q.2=p.2) s n := by
  rw [visits,visits_eq]
  exact tally_mono (by intro q h;rw [h]) _ _

theorem upper_le (Y : Int) (s : State) (n : Nat) : upper Y s n ≤ n := by
  unfold upper tally Mouth.times
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

end
end LangtonsAnt.RangePower.Junction
