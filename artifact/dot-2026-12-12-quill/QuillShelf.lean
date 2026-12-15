import QuillTile

/-!
# Returning above the row

The ladder leaves the east boundary to get up four levels; then
a westbound path stays at least two levels above the row's centre
until the unqueried final arrival.
-/
namespace LangtonsAnt.Pigment.Quill
open Orchid
set_option maxHeartbeats 1500000

def ladder := [true,false,true,false,true,true,false,true]

def shelf : Nat → List Bool
  | 0 => [true,false,true,false,true]
  | r+1 => tile false ++ shelf r

def path (r : Nat) := ladder++shelf r

def test (r : Nat) := path r++[false]

theorem shelf_len (r : Nat) : (shelf r).length=4*r+5 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [shelf,List.length_append,ih,show (tile false).length=4 by rfl]
    omega

theorem path_len (r : Nat) : (path r).length=4*r+13 := by
  rw [path,List.length_append,shelf_len,show ladder.length=8 by rfl]
  omega

theorem test_len (r : Nat) : (test r).length=4*r+14 := by
  rw [test,List.length_append,path_len,List.length_singleton]

def East (x y : Int) (p : Point) := x≤p.1 ∧ (p.1=x → p.2≤y+1)

def Above (x y : Int) (p : Point) := p.1≤x ∧ y+2≤p.2

def Clear (x y : Int) (p : Point) := x≤p.1 ∨ y+2≤p.2

theorem climb (x y : Int) :
    Segment (x,y) .east ladder (x,y+4) .west (East x y) := by
  constructor <;>
    simp [ladder,walk,exit,turn,move,Direction.right,Direction.left,East] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem slide (x y : Int) :
    Segment (x,y+4) .west (tile false) (x-2,y+4) .west
      (fun p => x-2<p.1 ∧ Above x y p) := by
  constructor <;>
    simp [tile,walk,exit,turn,move,Direction.right,Direction.left,Above] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem ledge (x y : Int) (r : Nat) :
    Segment (x,y+4) .west (shelf r) (x-2*r-2,y+1) .south (Above x y) := by
  induction r generalizing x with
  | zero =>
    constructor <;>
      simp [shelf,walk,exit,turn,move,Direction.right,Direction.left,Above] <;>
      (repeat' first | apply And.intro | (intro) | omega)
  | succ r ih =>
    rw [shelf,show x-2*↑(r+1:Nat)-2=x-2-2*r-2 by omega]
    apply (slide x y).link (ih (x-2))
    · unfold Above;intros;omega
    · exact fun _ h => h.2
    unfold Above;intros;omega

theorem returning (x y : Int) (r : Nat) :
    Segment (x,y) .east (path r) (x-2*r-2,y+1) .south (Clear x y) := by
  apply (climb x y).link (ledge x y r)
  · unfold East Above;intros;omega
  · exact fun _ h => .inl h.1
  exact fun _ h => .inr h.2

theorem loaded (x y : Int) (xs : List Bool) :
    Segment (x,y) .east (write xs++path xs.length) (x-2,y+1) .south
      (Clear x y) := by
  have v := returning (x+2*xs.length) y xs.length
  rw [show x+2*xs.length-2*xs.length-2=x-2 by omega] at v
  apply (row x y xs).link v
  · unfold Band Clear;intros;omega
  · exact fun _ h => .inl h.1
  unfold Clear;intros;omega

#print axioms test_len
#print axioms climb
#print axioms ledge
#print axioms returning
#print axioms loaded
end LangtonsAnt.Pigment.Quill
