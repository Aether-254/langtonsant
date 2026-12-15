import SlideBurst
import BookPressure

/-!
# Separate retrospective patches at separate window starts

A patch can be chosen independently for each window, even after
the whole path has been observed. It must stay fixed within the
window it is assigned to. The charge here counts window/query
pairs; an absolute time in overlapping windows can be counted
more than once.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize trace)
open Picket.Time (Covers seen_cover)
open Phase (outside)
noncomputable section

def errors (A : Nat → List Point) (s : State) (L n : Nat) :=
  ((List.range n).map (fun i => outside (A i) (run s i) L)).sum

variable {m L n : Nat} {A : Nat → List Point}

theorem local_cost (A : List Point) (s : State) (L : Nat) :
    rangeSize s L ≤ A.length + outside A s L := by
  obtain ⟨B,hb,he⟩ := augment A s L
  have ht := bounded he
  rwa [List.length_append,hb] at ht

theorem budget (s : State) (h : ∀ i<n, (A i).length≤m) (L : Nat) :
    load s L n ≤ m*n + errors A s L n := by
  induction n with
  | zero => simp [load_zero]
  | succ n ih =>
    have ht := ih (fun i hi => h i (by omega))
    have he := local_cost (A n) (run s n) L
    have hh := h n (Nat.lt_succ_self n)
    rw [load_succ,Nat.mul_succ]
    unfold errors at ht ⊢
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem eight (hc : Verified) (s : State) (h : ∀ i<8, (A i).length≤18)
    (hl : 48≤L) (hu : L≤56) : L-48≤errors A s L 8 := by
  have := Nat.le_trans (fourth hc hl hu s) (budget s h L)
  omega

theorem restricted (s : State) {w : Nat} {B : List Point} (h : Covers s w B)
    (hw : L+n≤w+1) : load s L n≤B.length*n := by
  induction n with
  | zero => rw [load_zero,Nat.mul_zero];exact Nat.le_refl _
  | succ n ih =>
    have ht := ih (by omega)
    have hh : Covers (run s n) L B := by
      intro i hi
      rw [trace,←run_add]
      exact h _ (by omega)
    rw [load_succ,Nat.mul_succ]
    exact Nat.add_le_add ht (bounded hh)

theorem nearly (hc : Verified) (ht : ∃ F, test 19 8 62 F=true) :
    ∃ s, Canonical s ∧ InkAtMost s 8 ∧ 151≤load s 55 8 ∧ load s 55 8≤152 := by
  obtain ⟨s,hs,hi,ha⟩ := plateau_of hc ht
  refine ⟨s,hs,hi,fourth hc (by decide) (by decide) s,?_⟩
  have hu := restricted (L:=55) (n:=8) s (seen_cover s 62) (by decide)
  change load s 55 8≤rangeSize s 62*8 at hu
  rw [ha 62 (by decide) (by decide)] at hu
  exact hu

end
end LangtonsAnt.RangePower.Root.TraceBook.Slide
