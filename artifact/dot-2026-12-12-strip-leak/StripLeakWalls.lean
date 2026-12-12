import StripLeakBound
import AxialEscape

/-!
# Occupation of a boundary layer

Assume a left wall, a floor and a ceiling, but no right wall.
Rotate the existing axial-current estimate so that its exponent
counts columns from the left wall. Use the nearer of floor and
ceiling for its base, and sum separately at each column depth.
-/

namespace LangtonsAnt.StripFive.Leak

open DiagonalStrip (visitTimes mem_visitTimes)
open StripRow (view view_run point signed)

variable {X B : Int} {s : State} {n H d : Nat}

theorem visits_view (r u : Bool) (s : State) (p : Point) (n : Nat) :
    visitTimes (view r u s) (point r u p) n = visitTimes s p n := by
  unfold visitTimes
  apply congrArg (fun f : Nat → Bool => (List.range n).filter f)
  funext j
  rw [view_run]
  cases r <;> cases u <;> simp [view,point,signed,Prod.ext_iff]

private theorem visits_east (s : State) (p : Point) (n : Nat) :
    visitTimes (rotateState .east s) (rotatePoint .east p) n = visitTimes s p n := by
  unfold visitTimes
  apply congrArg (fun f : Nat → Bool => (List.range n).filter f)
  funext j
  rw [rotate_run]
  simp [rotateState,rotatePoint,Prod.ext_iff,And.comm]

structure Wall (s : State) (n : Nat) (X B : Int) (H : Nat) : Prop where
  box : ∀ i, i<n → X ≤ (run s i).pos.1 ∧ B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H

theorem Wall.flipY (h : Wall s n X B H) : Wall (view true true s) n X (1-B-H) H := by
  constructor
  intro i hi
  have := h.box i hi
  rw [view_run]
  change X ≤ (run s i).pos.1 ∧ 1-B-(H:Int) ≤ -(run s i).pos.2 ∧ -(run s i).pos.2 < 1-B-H+H
  omega

private theorem Wall.from_top {D : Nat} (h : Wall s n X B H) (p : Point)
    (hx : p.1<X+d) (hy : B+H≤p.2+D) :
    (visitTimes s p n).length + 4 ≤ 4*(4*D+1)^d := by
  rw [←visits_east]
  apply AxialCurrent.upper_polynomial _ (X:=B+H) (Y:=1-X)
  · intro i hi
    have := h.box i hi
    rw [rotate_run]
    simp only [rotateState,rotatePoint]
    omega
  · exact hy
  · simp only [rotatePoint]; omega

theorem Wall.visits (h : Wall s n X B H) (p : Point) (hx : p.1<X+d) :
    (visitTimes s p n).length + 4 ≤ 4*(4*((H+1)/2)+1)^d := by
  by_cases hy : B+H ≤ p.2+↑((H+1)/2)
  · exact h.from_top p hx hy
  rw [←visits_view true true]
  apply h.flipY.from_top (point true true p) hx
  change 1-B-(H:Int)+(H:Int)≤ -p.2+↑((H+1)/2)
  omega

def times (s : State) (n : Nat) (f : Int → Bool) : List Nat :=
  (List.range n).filter fun i => f (run s i).pos.1

private theorem flat_limit {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (by intro b hb; exact h b (by simp [hb]))
    have ha := h a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem Wall.column (h : Wall s n X B H) (x : Int) (hx : x<X+d) :
    (times s n (fun z => decide (z=x))).length ≤ H * (4*(4*((H+1)/2)+1)^d-4) := by
  let logs (j : Nat) := visitTimes s (x,B+j) n
  let hits := times s n (fun z => decide (z=x))
  have hsub : hits ⊆ (List.range H).flatMap logs := by
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    have hi' := List.mem_range.mp hm
    have hb := h.box i hi'
    have he' : (run s i).pos.1=x := of_decide_eq_true he
    refine List.mem_flatMap.mpr ⟨((run s i).pos.2-B).toNat,List.mem_range.mpr (by omega),?_⟩
    apply mem_visitTimes.mpr
    exact ⟨hi',Prod.ext he' (by simp only; omega)⟩
  have hn : hits.Nodup := List.nodup_range.sublist List.filter_sublist
  apply Nat.le_trans (hn.length_le_of_subset hsub)
  suffices ((List.range H).flatMap logs).length ≤
      (List.range H).length * (4*(4*((H+1)/2)+1)^d-4) by simpa using this
  apply flat_limit
  intro j _
  have he := h.visits (x,B+j) (d:=d) hx
  unfold logs
  omega

end LangtonsAnt.StripFive.Leak
