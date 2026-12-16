import SignCrossFrequent

/-!
# Arbitrary boards: distinguish lack of supply from lack of motion

One Single cut already gives finite active supply. Conversely, with
infinite active supply the pair for each long block can be chosen at
any specified start. Such a pair need not have prior visits.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

theorem Single.supply (h : Single s R) : Supply s := by
  by_cases he : ∃ p, Remote s R p
  · obtain ⟨x,hx⟩ := he
    apply Supply.of_cover (xs:=x::square s.pos R)
    intro p hp
    rw [List.mem_cons,square_mem]
    by_cases hh : Near s.pos p R
    · exact Or.inr hh
    exact Or.inl (h p x ⟨hp,hh⟩ hx)
  exact supplied fun p hp => Classical.byContradiction (fun hn => he ⟨p,hp,hn⟩)

theorem Frequent.supply (h : Frequent s) : Supply s := by
  obtain ⟨R,L,T,hT⟩ := h
  obtain ⟨a,_,ha⟩ := hT T (Nat.le_refl _)
  exact ha.supply.earlier

theorem Remote.persist (h : Remote (run s n) (R+L) x) (ha : a≤L) :
    Remote (run s (n+a)) R x := by
  obtain ⟨j,hj,rfl⟩ := due h.1
  have hh : n+L<j := Nat.lt_of_not_ge fun he => h.2 (speed s hj.order (by omega))
  have hx : ¬Near (run s j).pos (run s n).pos (R+L) := by
    have he := h.2
    unfold Near at he ⊢
    omega
  exact ⟨(hj.keep (Nat.le_add_right _ _) (by omega)).used,reserve hx ha⟩

theorem missing (hs : ¬Supply s) (n R L : Nat) :
    ∃ x y, x≠y ∧ ∀ a, a≤L →
      Remote (run s (n+a)) R x ∧ Remote (run s (n+a)) R y := by
  apply Classical.byContradiction
  intro hn
  apply hs
  suffices Single (run s n) (R+L) from this.supply.earlier
  intro x y hx hy
  exact Classical.byContradiction fun he =>
    hn ⟨x,y,he,fun _ ha => ⟨hx.persist ha,hy.persist ha⟩⟩

theorem arbitrary : Frequent s ↔ Supply s ∧ Moves s :=
  ⟨fun h => ⟨h.supply,(test h.supply).mpr h⟩,fun h => frequent h.1 h.2⟩

theorem complete : Thick s ↔ ¬(Supply s ∧ Moves s) := by
  constructor
  · exact fun h hm => incompatible h (arbitrary.mpr hm)
  intro hn
  by_cases hs : Supply s
  · exact thick hs (fun hm => hn ⟨hs,hm⟩)
  intro T R L
  obtain ⟨x,y,hxy,h⟩ := missing hs T R L
  exact ⟨T,x,y,Nat.le_refl _,hxy,h⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
