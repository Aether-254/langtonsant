import LedgerPrice

/-!
# Split the ledger by current color

A charge at i is colored by the real board at i, before the
query at i. For prefetches this is after the prior query and
before the new one. A site seen for the first time in the
window still has its initial color if it needed to be imported
before that visit. Later changes cannot erase this first charge.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen_mem)
open Picket.Time (seen_cover)
noncomputable section

def painted (s : State) (b : Bool) (L : List Point) :=
  L.filter (fun p => s.board p == b)

def tint (s : State) (A : Plan) (b : Bool) (i : Nat) :=
  painted (run s i) b (extra s A i ++ bill s A i)

def colored (s : State) (A : Plan) (b : Bool) (n : Nat) :=
  (collect (tint s A b) n).length

def budget (s : State) (A : Plan) (b : Bool) (n : Nat) :=
  (painted s b (A 0)).length + colored s A b n

variable {s : State} {A : Plan} {i j m n : Nat} {p : Point} {b : Bool}

theorem paint_sum (s : State) (L : List Point) :
    (painted s true L).length+(painted s false L).length=L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold painted at *
    simp at ih
    cases h : s.board p <;> simp [h] <;> omega

theorem colored_step (s : State) (A : Plan) (b : Bool) (n : Nat) :
    colored s A b (n+1) = colored s A b n+(tint s A b n).length := by
  rw [colored,collect_step,List.length_append];rfl

theorem colored_sum (s : State) (A : Plan) (n : Nat) :
    colored s A true n+colored s A false n=charge s A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := paint_sum (run s n) (extra s A n ++ bill s A n)
    change (tint s A true n).length+(tint s A false n).length=_ at ht
    rw [List.length_append] at ht
    unfold charge at ih ⊢
    rw [colored_step,colored_step,failure_step,paid_step]
    omega

theorem budget_sum (s : State) (A : Plan) (n : Nat) :
    budget s A true n+budget s A false n=(A 0).length + charge s A n := by
  have := paint_sum s (A 0)
  have := colored_sum s A n
  unfold budget
  omega

theorem unchanged (h : ∀ j<i, p≠trace s j) : (run s i).board p=s.board p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : p≠(run s i).pos := h i (Nat.lt_succ_self i)
    rw [run_succ]
    simpa only [step,flip,ite_eq_right he] using ih (fun j hj => h j (by omega))

theorem color_entry (hp : p∈trace s i :: A i) (hi : i<n) (hc : s.board p=b) :
    p∈painted s b (A 0) ++ collect (tint s A b) n := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : ∃ j<i, p=trace s j
    · obtain ⟨j,hj,hp⟩ := he
      exact ih j hj (List.mem_cons.mpr (.inl hp)) (by omega)
    have ht : (run s i).board p=b :=
      (unchanged (fun j hj h => he ⟨j,hj,h⟩)).trans hc
    have hbuy (h : p∈extra s A i ++ bill s A i) :
        p∈painted s b (A 0) ++ collect (tint s A b) n :=
      List.mem_append.mpr (.inr (collect_mem.mpr
        ⟨i,hi,List.mem_filter.mpr ⟨h,by simp [ht]⟩⟩))
    by_cases ha : p∈A i
    · cases i with
      | zero =>
        exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ha,by simp [hc]⟩))
      | succ i =>
        by_cases hu : p∈trace s i :: A i
        · exact ih i (Nat.lt_succ_self i) hu (by omega)
        exact hbuy (List.mem_append.mpr (.inl (extra_mem.mpr ⟨ha,hu⟩)))
    have hq := (List.mem_cons.mp hp).resolve_right ha
    subst p
    exact hbuy (List.mem_append.mpr (.inr (by simp [bill,ha])))

theorem initial (s : State) (A : Plan) (b : Bool) (n : Nat) :
    Sparse s (sites s n) b (painted s b (A 0) ++ collect (tint s A b) n) := by
  intro p hp hb
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
  exact color_entry List.mem_cons_self hi hb

theorem clock (hc : Verified) (hm : m≤18) (ha : rangeSize s n≤m)
    (A : Plan) (b : Bool) : n≤chart m (budget s A b n) :=
  upper hc hm ha (by rw [List.length_append];exact Nat.le_refl _)
    (initial s A b n) (seen_cover _ _)

theorem maximal_cost (hc : Verified) (hm : m≤18)
    (ha : rangeSize s (cap m)≤m) (A : Plan) (b : Bool) :
    ink m ≤ budget s A b (cap m) :=
  (ink_threshold hm _).mp (Nat.le_antisymm (bounded hm _) (clock hc hm ha A b))

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
