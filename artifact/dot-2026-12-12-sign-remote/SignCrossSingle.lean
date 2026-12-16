import SignCrossSupply

/-!
# Radius and stock at a single witness cut

Only one extra slot is needed for a remote site. It may remain empty,
and the slot's location need not agree across different cuts.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

theorem single_iff : Single s R ↔
    ∃ x, ∀ p, Used s p → p∈x::square s.pos R := by
  constructor
  · intro h
    by_cases he : ∃ x, Remote s R x
    · obtain ⟨x,hx⟩ := he
      refine ⟨x,?_⟩
      intro p hp
      rw [List.mem_cons,square_mem]
      by_cases hn : Near s.pos p R
      · exact Or.inr hn
      exact Or.inl (h p x ⟨hp,hn⟩ hx)
    exact ⟨s.pos,fun p hp => List.mem_cons_of_mem _ ((square_mem _ _ _).mpr
      (Classical.byContradiction fun hn => he ⟨p,hp,hn⟩))⟩
  rintro ⟨x,hx⟩ p q hp hq
  have hy (y : Point) (hu : Remote s R y) : y=x :=
    (List.mem_cons.mp (hx y hu.1)).resolve_right fun he => hu.2 ((square_mem _ _ _).mp he)
  exact (hy p hp).trans (hy q hq).symm

theorem Single.initial (h : Single (run s n) R) :
    ∃ x, ∀ p, Used s p → p∈Trim.visits s n ++ (x::square (run s n).pos R) := by
  obtain ⟨x,hx⟩ := single_iff.mp h
  refine ⟨x,?_⟩
  rintro p ⟨⟨k,hk⟩,hb⟩
  apply List.mem_append.mpr
  by_cases he : p∈Trim.visits s n
  · exact Or.inl he
  have hl : n≤k := Nat.le_of_not_gt fun hg => he (visit_iff.mpr ⟨k,hg,hk⟩)
  exact Or.inr (hx _ ⟨⟨k-n,by rwa [←run_add,Nat.add_sub_cancel' hl]⟩,(unchanged he).trans hb⟩)

theorem Single.backward (h : Single (run s n) R) : Supply s := by
  obtain ⟨x,hx⟩ := h.initial
  exact Supply.of_cover hx

theorem Single.price (h : Single (run s n) R) {xs : List Point} (hx : Stock s xs) :
    xs.length≤n+(2*R+1)^2+1 := by
  obtain ⟨x,he⟩ := h.initial
  have hs : xs⊆Trim.visits s n ++ (x::square (run s n).pos R) :=
    fun {p} hp => he _ ((hx.mem p).mp hp)
  have hl := hx.clean.length_le_of_subset hs
  rw [List.length_append,Trim.visits,List.length_map,List.length_range,
      List.length_cons,area,bits] at hl
  omega

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
