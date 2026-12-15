import BookExact

/-!
# Sliding-window submodularity

A union window can be covered by concatenating the first cover
with just those entries of the second absent from the first. The
discarded entries suffice to cover the intersection window. All
intervals here count queries, not the extra terminal position.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (trace rangeSize)

def join (A B : List Point) := A ++ B.filter (fun p => decide (p∉A))
def meet (A B : List Point) := B.filter (fun p => decide (p∈A))

variable {s : State} {A B : List Point} {x y z n : Nat}

theorem left {p : Point} (h : p∈A) : p∈join A B :=
  List.mem_append.mpr (Or.inl h)

theorem right {p : Point} (h : p∈B) : p∈join A B := by
  by_cases hp : p∈A
  · exact left hp
  · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true hp⟩))

theorem add_sizes (A B : List Point) :
    (join A B).length + (meet A B).length = A.length+B.length := by
  unfold join meet
  rw [List.length_append]
  induction B with
  | nil => simp
  | cons p B ih =>
    simp at ih
    by_cases hp : p∈A <;> simp [hp] <;> omega

theorem full (ha : Covers s (x+y) A) (hb : Covers (run s x) (y+z) B) :
    Covers s (x+y+z) (join A B) := by
  intro i hi
  by_cases hl : i<x+y
  · exact left (ha i hl)
  have hr := hb (i-x) (by omega)
  rw [trace,←run_add,Nat.add_sub_of_le (by omega : x≤i)] at hr
  exact right hr

theorem middle (ha : Covers s (x+y) A) (hb : Covers (run s x) (y+z) B) :
    Covers (run s x) y (meet A B) := by
  intro i hi
  apply List.mem_filter.mpr
  refine ⟨hb i (by omega),decide_eq_true ?_⟩
  rw [trace,←run_add]
  exact ha _ (by omega)

theorem bounded (h : Covers s n A) : rangeSize s n≤A.length := by
  apply RangePower.cover (t:=0)
  intro i hi
  rw [Nat.zero_add]
  exact h i hi

theorem submodular (s : State) (x y z : Nat) :
    rangeSize s (x+y+z) + rangeSize (run s x) y ≤
      rangeSize s (x+y) + rangeSize (run s x) (y+z) := by
  have ha := seen_cover s (x+y)
  have hb := seen_cover (run s x) (y+z)
  have ht := Nat.add_le_add (bounded (full ha hb)) (bounded (middle ha hb))
  rw [add_sizes] at ht
  exact ht

theorem equal_span (s : State) {d L : Nat} (hd : d≤L) :
    rangeSize s (L+d) + rangeSize (run s d) (L-d) ≤
      rangeSize s L + rangeSize (run s d) L := by
  have ht := submodular s d (L-d) d
  rw [Nat.add_sub_of_le hd,Nat.sub_add_cancel hd] at ht
  exact ht

end LangtonsAnt.RangePower.Root.TraceBook.Slide
