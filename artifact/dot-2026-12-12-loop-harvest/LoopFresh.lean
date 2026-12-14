import LoopScreen

/-!
# Genuinely new odd sites between selected cuts

If the later board is outside a sufficiently large ball around the
initial one, deleting all sites queried before m and any additional
finite list still leaves many differences. Every such site has an odd
number of queries between m and the later cut.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count)
open Hamming (Ball)
noncomputable section

def Fresh (s : State) (m t : Nat) (E : List Point) (J : Nat) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ J < xs.length ∧
    ∀ z ∈ xs, z ∉ E ∧ (∀ u < m, (run s u).pos ≠ z) ∧
      s.board z ≠ (run s t).board z ∧ (run s m).board z ≠ (run s t).board z ∧
      count s m (t-m) z % 2 = 1

variable {s : State} {p : Point} {m t J : Nat} {E : List Point}

private theorem untouched (h : ∀ u < m, (run s u).pos ≠ p) :
    s.board p = (run s m).board p := by
  have he : DiagonalStrip.visitTimes s p m = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hm,hp⟩ := DiagonalStrip.mem_visitTimes.mp hi
    exact h i hm hp
  rw [parity,visits,he]
  rfl

theorem fresh_of_far (hm : m < t) (h : ¬ Ball s.board (m + E.length + J) (run s t)) :
    Fresh s m t E J := by
  obtain ⟨xs,hx,hc⟩ := Hamming.exact_differences s 0 t
  rw [run_zero] at hc
  let used := (List.range m).map (fun u => (run s u).pos) ++ E
  let ys := xs.filter (fun z => decide (z ∉ used))
  refine ⟨ys,hx.filter _,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro hl
    apply h
    refine ⟨used ++ ys,?_,?_⟩
    · simp only [used,List.length_append,List.length_map,List.length_range]
      exact Nat.add_le_add_left hl _
    · intro z hz
      by_cases hu : z ∈ used
      · exact List.mem_append_left _ hu
      · exact List.mem_append_right _
          (List.mem_filter.mpr ⟨(hc z).mpr (Ne.symm hz),decide_eq_true hu⟩)
  · intro z hz
    obtain ⟨hx,hu⟩ := List.mem_filter.mp hz
    have hn := of_decide_eq_true hu
    have hs (u : Nat) (hi : u < m) (he : (run s u).pos=z) : False :=
      hn (List.mem_append_left _ (List.mem_map.mpr ⟨u,List.mem_range.mpr hi,he⟩))
    have hd := (hc z).mp hx
    have he : (run s m).board z ≠ (run s t).board z :=
      fun he => hd ((untouched hs).trans he)
    refine ⟨fun hm => hn (List.mem_append_right _ hm),hs,hd,he,?_⟩
    have hh := parity (run s m) (t-m) z
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt hm)] at hh
    have hp := mt hh.mpr he
    change visits (run s m) (t-m) z % 2 = 1
    omega

theorem Fresh.distance (h : Fresh s m t E J) : J < Hamming.distance s m t := by
  obtain ⟨xs,hx,hl,he⟩ := h
  let D := Classical.choose (Hamming.exact_differences s m t)
  have hd : xs ⊆ D := fun z hz =>
    ((Classical.choose_spec (Hamming.exact_differences s m t)).2 z).mpr (he z hz).2.2.2.1
  exact Nat.lt_of_lt_of_le hl (hx.length_le_of_subset hd)

theorem Fresh.black {seed : List Point} (h : Fresh s m t (E ++ seed) J)
    (hs : ∀ z, s.board z = true → z ∈ seed) :
    ∃ xs : List Point, xs.Nodup ∧ J < xs.length ∧
      ∀ z ∈ xs, z ∉ E ∧ (∀ u < m, (run s u).pos ≠ z) ∧
        s.board z = false ∧ (run s t).board z = true ∧ count s m (t-m) z % 2 = 1 := by
  obtain ⟨xs,hx,hl,he⟩ := h
  refine ⟨xs,hx,hl,?_⟩
  intro z hz
  obtain ⟨hn,hu,hd,_,ho⟩ := he z hz
  have hh : s.board z ≠ true := fun he => hn (List.mem_append_right _ (hs z he))
  refine ⟨fun hm => hn (List.mem_append_left _ hm),hu,?_,?_,ho⟩
  · cases ha : s.board z <;> simp_all
  · cases ha : s.board z <;> cases hb : (run s t).board z <;> simp_all

end
end LangtonsAnt.RangePower.Patch.Loop
