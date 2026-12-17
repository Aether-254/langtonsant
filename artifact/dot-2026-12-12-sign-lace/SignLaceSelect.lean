import SignLaceMinimum

/-!
# Selecting the second row

If the second window contained k starts ≤c it too would realize c.
But a start determines its next visit, and the two end windows are
disjoint. Another H starts at most lie immediately above c.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral Bilateral.Active Age

variable {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}

def low (c : Nat) (xs : List (Nat × Nat)) := xs.filter (fun x => decide (x.1≤c))
def mid (c H : Nat) (xs : List (Nat × Nat)) :=
  xs.filter (fun x => decide (c<x.1 ∧ x.1≤c+H))
def high (c H : Nat) (xs : List (Nat × Nat)) := xs.filter (fun x => decide (c+H<x.1))

theorem parts (c H : Nat) (xs : List (Nat × Nat)) :
    (low c xs).length+(mid c H xs).length+(high c H xs).length=xs.length := by
  unfold low mid high
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.length_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem mid_size (hx : Row s P T A n M xs) (c H : Nat) :
    (mid c H xs).length≤H := by
  have hh : Row s P T A n M (mid c H xs) := hx.select _
  have hu : (mid c H xs).map Prod.fst ⊆ List.range' (c+1) H := by
    intro j hj
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hj
    have he : c<x.1 ∧ x.1≤c+H := of_decide_eq_true (List.mem_filter.mp hm).2
    apply List.mem_range'.mpr
    exact ⟨x.1-(c+1),by omega,by rw [Nat.one_mul];omega⟩
  simpa using hh.starts.length_le_of_subset hu

theorem few (hk : 0<k) (h : Minimal s P T A M B k c)
    (hn : B≤n) (hx : Row s P T A n M xs) (hl : k≤xs.length)
    (hb : ∀ x∈xs, x.1≤c) (hy : Row s P T A (n+M+G) M ys) :
    (low c ys).length<k := by
  apply Nat.lt_of_not_ge
  intro hu
  obtain ⟨x,hr,hc⟩ := attain hk h hn hx hl hb
  have hz : Row s P T A (n+M+G) M (low c ys) := hy.select _
  obtain ⟨y,hs,hd⟩ := attain hk h (by omega : B≤n+M+G) hz hu
    (fun y he => of_decide_eq_true (List.mem_filter.mp he).2)
  have hp := hx.each x hr
  have hq := hz.each y hs
  have ht := hp.before
  have hv := hq.after
  exact hp.starts hq (by omega) (hc.trans hd.symm)

theorem many (hy : Row s P T A n M ys) (hf : (low c ys).length<k)
    (hl : 2*k-1+H≤ys.length) : k≤(high c H ys).length := by
  have := parts c H ys
  have := mid_size hy c H
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
