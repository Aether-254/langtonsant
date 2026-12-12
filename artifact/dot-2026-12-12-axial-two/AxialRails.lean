import Std
import Lean.Elab.Tactic.Omega

/-!
# A timed interface for rows of a two-cell axial word

Each row has two strictly ordered streams of integer event times.
At a vertical arrival the tag says "from the preceding row";
at a horizontal arrival it says "will go to the preceding row".
Changing the tag on alternate events gives the horizontal direction.
An east pair shifts the clock by -m, a west pair by m+1 (P = 8m+4).
The same interface reads from top to bottom by swapping the rails.
-/

namespace LangtonsAnt.AxialRails

abbrev Events := List (Int × Bool)

def port (xs : Events) (b : Bool) : List Int :=
  (xs.filter fun x => x.2 == b).map Prod.fst

def alternate (xs : Events) : Events :=
  (xs.zip (List.range xs.length)).map fun p =>
    (p.1.1,p.1.2 ^^ decide (p.2 % 2 = 1))

def delta (m : Int) (fwd b : Bool) : Int :=
  if b = fwd then -m else m+1

structure Boundary where
  enter : List Int
  leave : List Int
  deriving Repr, DecidableEq

def Boundary.swap (a : Boundary) : Boundary := ⟨a.leave,a.enter⟩

def Boundary.size (a : Boundary) : Nat := a.enter.length

def blank : Boundary := ⟨[],[]⟩

/-- Orientation fwd=true reads from the bottom. Reading from the top
exchanges east and west, and exchanges the roles of the two interfaces. -/
structure Fits (m : Int) (fwd : Bool) (a b : Boundary) (q c : Events) : Prop where
  qOrder : (q.map Prod.fst).Pairwise (· < ·)
  cOrder : (c.map Prod.fst).Pairwise (· < ·)
  qIn : port q true = a.leave
  cIn : port c true = a.enter
  qOut : port q false = b.enter
  cOut : port c false = b.leave
  shift : ∀ d, (port (alternate q) d).map (fun t => t + delta m fwd d) =
    port (alternate c) d

/-- h nonempty successive cuts with total one-way traffic k. -/
inductive Chain (m : Int) (fwd : Bool) : Boundary → Nat → Nat → Prop
  | done {a} : Chain m fwd a 0 0
  | more {a b q c h k}
      (fit : Fits m fwd a b q c) (nz : 0 < b.size)
      (balanced : b.leave.length = b.size)
      (tail : Chain m fwd b h k) : Chain m fwd a (h+1) (b.size+k)

def invert (xs : Events) : Events := xs.map fun x => (x.1,!x.2)

theorem port_invert (xs : Events) (d : Bool) :
    port (invert xs) d = port xs (!d) := by
  unfold port invert
  rw [List.filter_map,List.map_map]
  have he : (fun x : Int × Bool => x.2 == d) ∘ (fun x : Int × Bool => (x.1,!x.2)) =
      (fun x : Int × Bool => x.2 == (!d)) := by
    funext x
    cases x with
    | mk t b => cases b <;> cases d <;> rfl
  rw [he]
  rfl

theorem alternate_invert (xs : Events) :
    alternate (invert xs) = invert (alternate xs) := by
  simp only [alternate,invert,List.length_map,List.zip_map_left,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨t,b⟩,i⟩ _
  simp only [Function.comp_apply,Prod.map_apply,id_eq]
  cases b <;> cases decide (i % 2 = 1) <;> rfl

theorem Fits.reverse {m : Int} {fwd : Bool} {a b : Boundary} {q c : Events}
    (h : Fits m fwd a b q c) :
    Fits m (!fwd) b.swap a.swap (invert q) (invert c) := by
  constructor
  · exact (by simpa only [invert,List.map_map,Function.comp_def] using h.qOrder)
  · exact (by simpa only [invert,List.map_map,Function.comp_def] using h.cOrder)
  · rw [port_invert]; exact h.qOut
  · rw [port_invert]; exact h.cOut
  · rw [port_invert]; exact h.qIn
  · rw [port_invert]; exact h.cIn
  · intro d
    rw [alternate_invert,alternate_invert,port_invert,port_invert,
      show delta m (!fwd) d = delta m fwd (!d) by cases fwd <;> cases d <;> rfl]
    exact h.shift _

end LangtonsAnt.AxialRails
