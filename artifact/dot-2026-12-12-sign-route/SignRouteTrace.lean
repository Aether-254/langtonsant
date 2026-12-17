import SignTraceAge

/-!
# Time-indexed routes inside the observed oriented trace

A retained index i names exactly the edge from query i to query i+1.
Indices must strictly increase and stay in [a,b). Consecutive edges
must join even when a whole loop has been skipped in the original
path. No reverse edges, extra connectors or future steps are allowed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

def site (s : State) (i : Nat) := (run s i).pos

def Stitched (s : State) : Point → List Nat → Point → Prop
  | p, [], q => p=q
  | p, i::ts, q => p=site s i ∧ Stitched s (site s (i+1)) ts q

structure Trace (s : State) (a b : Nat) (ts : List Nat) : Prop where
  ordered : a≤b
  sorted : ts.Pairwise (· < ·)
  inside : ∀ i∈ts, a≤i ∧ i<b
  path : Stitched s (site s a) ts (site s b)

variable {s : State} {a b c i j t : Nat} {xs ys : List Nat} {p q r : Point}

theorem Stitched.append (h : Stitched s p xs q) (g : Stitched s q ys r) :
    Stitched s p (xs++ys) r := by
  induction xs generalizing p with
  | nil =>
    have he : p=q := h
    rwa [List.nil_append,he]
  | cons i xs ih =>
    rw [Stitched] at h
    exact ⟨h.1,ih h.2⟩

theorem Trace.append (h : Trace s a b xs) (g : Trace s b c ys) :
    Trace s a c (xs++ys) := by
  refine ⟨Nat.le_trans h.ordered g.ordered,?_,?_,h.path.append g.path⟩
  · apply List.pairwise_append.mpr
    exact ⟨h.sorted,g.sorted,fun i hi j hj =>
      Nat.lt_of_lt_of_le (h.inside i hi).2 (g.inside j hj).1⟩
  intro i hi
  rcases List.mem_append.mp hi with hx|hy
  · obtain ⟨ha,hb⟩ := h.inside i hx
    exact ⟨ha,Nat.lt_of_lt_of_le hb g.ordered⟩
  obtain ⟨hb,hc⟩ := g.inside i hy
  exact ⟨Nat.le_trans h.ordered hb,hc⟩

theorem jump (h : i≤j) (he : site s i=site s j) : Trace s i j [] :=
  ⟨h,by simp,by simp,he⟩

theorem single (s : State) (i : Nat) : Trace s i (i+1) [i] := by
  refine ⟨by omega,by simp,?_,⟨rfl,rfl⟩⟩
  intro j hj
  have he := List.mem_singleton.mp hj
  omega

def chunk (a : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => chunk a d ++ [a+d]

theorem size (a d : Nat) : (chunk a d).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [chunk,List.length_append,ih];rfl

theorem stamps (a d i : Nat) : i∈chunk a d ↔ a≤i ∧ i<a+d := by
  induction d with
  | zero => simp [chunk]
  | succ d ih =>
    rw [chunk,List.mem_append,ih,List.mem_singleton]
    omega

theorem straight (s : State) (a d : Nat) : Trace s a (a+d) (chunk a d) := by
  induction d with
  | zero => exact jump (Nat.le_refl _) rfl
  | succ d ih => exact ih.append (single s (a+d))

theorem Trace.splice (h : Trace s a i xs) (he : Next s i j) (ht : j≤t) :
    Trace s a t (xs++chunk j (t-j)) := by
  have hu := h.append (jump (Nat.le_of_lt he.order) he.same)
  rw [List.append_nil] at hu
  have hv := straight s j (t-j)
  rw [Nat.add_sub_cancel' ht] at hv
  exact hu.append hv

theorem Trace.splice_exact (h : Trace s a i xs) (he : Next s i j) (ht : j≤t) :
    Trace s a t (xs++chunk j (t-j)) ∧
    (xs++chunk j (t-j)).length = xs.length + (t-j) ∧
    ∀ u, u∈xs++chunk j (t-j) ↔ u∈xs ∨ (j≤u ∧ u<t) := by
  refine ⟨h.splice he ht,?_,?_⟩
  · rw [List.length_append,size]
  intro u
  rw [List.mem_append,stamps,Nat.add_sub_cancel' ht]

theorem Trace.skipped (h : Trace s a i xs) (he : Next s i j) (ht : j≤t)
    {u : Nat} (hu : i≤u) (hv : u<j) : u∉xs++chunk j (t-j) := by
  intro hx
  rcases ((h.splice_exact he ht).2.2 u).mp hx with hx|hx
  · exact (Nat.not_le_of_lt (h.inside u hx).2) hu
  exact (Nat.not_le_of_lt hv) hx.1

theorem between (s : State) (h : i≤j) : Trace s i j (chunk i (j-i)) := by
  have hu := straight s i (j-i)
  rwa [Nat.add_sub_cancel' h] at hu

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
