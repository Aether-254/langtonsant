import CompassStep
import PocketFit

/-!
# Reconstructing colors from a list of positions

The list for n moves includes the initial position and both
endpoints of every one of those moves. The turn on the first visit
back to the start, if observed, gives the missing initial color:
that mark has been flipped exactly once.
-/
namespace LangtonsAnt.Pigment.Compass
open Meter
set_option maxHeartbeats 0
variable {s t : State} {k n : Nat}

def steps (s : State) (n : Nat) : List Point :=
  (List.range (n+1)).map fun j => (run s j).pos

def visit (xs : List Point) (k : Nat) := xs[k]?.getD (0,0)

def corner (xs : List Point) (k : Nat) :=
  color (bearing (visit xs (k-1)) (visit xs k))
    (bearing (visit xs k) (visit xs (k+1)))

def decode (xs : List Point) (n : Nat) (start : Bool) :=
  (List.range n).map fun j => if j=0 then start else corner xs j

def First (xs : List Point) (k : Nat) : Prop :=
  0<k ∧ visit xs k=visit xs 0 ∧ ∀ j∈List.range k, 0<j → visit xs j≠visit xs 0

instance (xs : List Point) (k : Nat) : Decidable (First xs k) := by
  unfold First;infer_instance

theorem observed (h : k≤n) : visit (steps s n) k=(run s k).pos := by
  unfold visit
  have l : k<(steps s n).length := by simp [steps];omega
  rw [List.getElem?_eq_getElem l]
  simp [steps]

theorem turning (a : 0<k) (b : k<n) : corner (steps s n) k=readColor s k := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [corner,Nat.add_sub_cancel,observed (show j≤n by omega),
      observed (show j+1≤n by omega),observed (show j+1+1≤n by omega),leg,swing]

theorem complete (s : State) (n : Nat) :
    decode (steps s n) n (readColor s 0)=sample s n := by
  simp only [decode,sample,List.map_inj_left,List.mem_range]
  intro k l
  split
  · subst k;rfl
  exact turning (by omega) l

theorem first_color (a : k<n) (h : First (steps s n) k) :
    (!corner (steps s n) k)=readColor s 0 := by
  obtain ⟨b,hit,prior⟩ := h
  rw [observed (by omega),observed (by omega),run_zero] at hit
  have early : ∀ j<k-1, (run (run s 1) j).pos≠s.pos := by
    intro j l
    have f := prior (1+j) (List.mem_range.mpr (by omega)) (by omega)
    rw [observed (by omega),observed (by omega),run_zero,run_add] at f
    exact f
  have clean := TraceHull.untouched (run s 1) (k-1) s.pos early
  rw [←run_add,show 1+(k-1)=k by omega] at clean
  rw [turning b a]
  unfold readColor
  rw [hit,clean]
  change (!flip s.board s.pos s.pos)=s.board s.pos
  simp

theorem first_exists (h : ∃ k, 0<k ∧ k<n ∧ (run s k).pos=s.pos) :
    ∃ k<n, First (steps s n) k := by
  have aux (m : Nat) (b : 0<m) (l : m<n) (a : (run s m).pos=s.pos) :
      ∃ k<n, First (steps s n) k := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases e : ∃ t<m, 0<t ∧ (run s t).pos=s.pos
      · obtain ⟨t,u,v,w⟩ := e
        exact ih t u v (by omega) w
      refine ⟨m,l,b,?_,?_⟩
      · rw [observed (by omega),observed (by omega),run_zero,a]
      intro j u v
      have lt := List.mem_range.mp u
      rw [observed (by omega),observed (by omega),run_zero]
      exact fun r => e ⟨j,lt,v,r⟩
  obtain ⟨k,b,l,a⟩ := h
  exact aux k b l a

theorem clue (d : Direction) (e : s.dir=d) (l : 0<n) :
    color d (bearing (visit (steps s n) 0) (visit (steps s n) 1))=readColor s 0 := by
  rw [observed (by omega),observed (by omega),←e,leg]
  exact swing s 0

#print axioms observed
#print axioms turning
#print axioms complete
#print axioms first_color
#print axioms first_exists
#print axioms clue
end LangtonsAnt.Pigment.Compass
