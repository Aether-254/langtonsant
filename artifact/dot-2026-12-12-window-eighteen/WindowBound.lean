import WindowLocal

/-!
## Exact thresholds 16 and 17 outside a finite window

Under an eighteen-mark excess for the good cores, at sixteen
exterior marks the zero-extended window itself must be bad. At
seventeen either that happens or retaining one *present* exterior
mark gives a bad configuration, with pose unchanged throughout.
-/
namespace LangtonsAnt.LowBlack.AtWindow

variable {P : State → Prop} {xs ys : List Point} {u : State}

theorem exposed_sixteen (h : Exposed P xs u ys) (hl : ys.length ≤ 16) :
    ¬ P (crop xs u) := by
  obtain ⟨zs,_,hz,_,hn⟩ := h
  have he : zs = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [he,List.nil_append] using hn

theorem exposed_seventeen (h : Exposed P xs u ys) (hl : ys.length ≤ 17) (hp : P (crop xs u)) :
    ∃ q ∈ ys, q ∉ xs ∧ u.board q = true ∧ ¬ P (crop (q::xs) u) := by
  obtain ⟨zs,_,hz,hm,hn⟩ := h
  cases zs with
  | nil => exact (hn hp).elim
  | cons q qs =>
    rw [List.length_cons] at hz
    have he : qs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨hx,hq,hy⟩ := hm q (List.mem_cons_self)
    exact ⟨q,hy,hx,hq,by simpa only [he,List.cons_append,List.nil_append] using hn⟩

theorem uniform (s : State) (xs : List Point) (P : State → Prop)
    (fee : ∀ {k} (c : Cluster s k), FiniteSupport s.board → P c.core → c.marks.length+18 ≤ k) :
    ∃ T, ∀ n ≥ T, ∀ ys, Covers xs (run s n) ys →
      P (crop xs (run s n)) →
      17 ≤ ys.length ∧
      (ys.length = 17 → ∃ q ∈ ys, q ∉ xs ∧ (run s n).board q = true ∧
        ¬ P (crop (q::xs) (run s n))) := by
  obtain ⟨T,hT⟩ := expose s xs P fee
  refine ⟨T,fun n hn ys hy hp => ⟨?_,?_⟩⟩
  · exact Nat.le_of_not_gt fun hl => exposed_sixteen (hT n hn ys hy (by omega)) (by omega) hp
  · exact fun he => exposed_seventeen (hT n hn ys hy (by omega)) (by omega) hp

end LangtonsAnt.LowBlack.AtWindow
