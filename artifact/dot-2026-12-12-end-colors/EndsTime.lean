import EndsPair
import MeshWindow

/-!
# Temporal obstruction from endpoint separation

Unlike a bound charging all initial or all terminal ink, this uses only
the proximity of both colors at both ends, in chronological order.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (rangeSize range_grows range_mono)
open Bent (exterior)

noncomputable section

variable {s : State} {D : Int → Prop} {G : List Point} {m n K P : Nat}

theorem guarded_time (h : Spaced D (5+2*m)) (hm : m≤3) (hg : Guards s n G) :
    n < deadline m (visits Prod.fst D s n) (G.length+1) ∧
    n < deadline m (visits Prod.snd D s n) (G.length+1) := by
  have hh := h.mono (by omega : 5+2*m≤11)
  have hx := guarded_range (columns hh) hg
  have hy := guarded_range (rows hh) hg
  have h₁ := Nat.le_trans hx (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (sites_le Prod.fst D s n)) _)
  have h₂ := Nat.le_trans hy (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (sites_le Prod.snd D s n)) _)
  have ⟨ht,hu⟩ := mixed s n h
  exact ⟨Nat.lt_of_lt_of_le ht (charge_mono h₁ (Nat.le_refl _)),
    Nat.lt_of_lt_of_le hu (charge_mono h₂ (Nat.le_refl _))⟩

theorem contact_time (s : State) (n : Nat) (b c : Bool)
    (h : Spaced D (5+2*m)) (hm : m≤3) :
    n < (scale m*(visits Prod.fst D s n+budget s n b c+2))^(m+2) ∧
    n < (scale m*(visits Prod.snd D s n+budget s n b c+2))^(m+2) := by
  obtain ⟨G,hg,he⟩ := budget_guard s n b c
  have ⟨hx,hy⟩ := guarded_time h hm hg
  rw [←he]
  exact ⟨Nat.lt_of_lt_of_le hx (polynomial hm _ _),Nat.lt_of_lt_of_le hy (polynomial hm _ _)⟩

theorem needs_contact (h : Spaced D (5+2*m)) (hm : m≤3)
    (hv : visits Prod.fst D s n≤K ∨ visits Prod.snd D s n≤K)
    (hn : deadline m K (P+1)≤n) (hg : Guards s n G) : P<G.length := by
  have ⟨hx,hy⟩ := guarded_time h hm hg
  apply Nat.lt_of_not_ge
  intro he
  rcases hv with hx'|hy'
  · exact Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hx' (Nat.succ_le_succ he)) hn) hx
  · exact Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hy' (Nat.succ_le_succ he)) hn) hy

/-- After deleting *any* P witness sites there is still a center with
all four witnesses among the surviving sites. The center itself may
belong to G. Orientation d can swap the two axes. -/
theorem resilient (h : Spaced D (5+2*m)) (hm : m≤3)
    (hv : visits Prod.fst D s n≤K ∨ visits Prod.snd D s n≤K)
    (hn : deadline m K (P+1)≤n) (G : List Point) (hg : G.length≤P) :
    ∃ d i, i<n ∧ Uncovered (rotateState d s) n i (G.map (rotatePoint d)) := by
  apply Classical.byContradiction
  intro he
  have hh : Guards s n G := fun d i hi hu => he ⟨d,i,hi,hu⟩
  exact Nat.not_lt_of_ge hg (needs_contact h hm hv hn hh)

/-- A contact of *each prescribed ordered pair of colors* survives
deletion of an arbitrary P sites. Its endpoints are not necessarily
different if a site was revisited. -/
theorem survives (h : Spaced D (5+2*m)) (hm : m≤3)
    (hv : visits Prod.fst D s n≤K ∨ visits Prod.snd D s n≤K)
    (hn : deadline m K (P+1)≤n) (G : List Point) (hg : G.length≤P) (b c : Bool) :
    ∃ p q, Contact s n b c p q ∧ p∉G ∧ q∉G := by
  apply Classical.byContradiction
  intro he
  have hh : Meets s n b c G := by
    intro p q hp
    by_cases h₀ : p∈G
    · exact Or.inl h₀
    · exact Or.inr (Classical.byContradiction (fun h₁ => he ⟨p,q,hp,h₀,h₁⟩))
  exact Nat.not_lt_of_ge hg (needs_contact h hm hv hn hh.guards)

theorem density_of_separation (s : State) (P : Nat) {r d : Nat} (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S → ∀ G, Guards s n G → G.length≤P →
      r*rangeSize s n ≤ d*(exterior S s n).length := by
  let C := 817*(P+2)
  obtain ⟨N,hN⟩ := range_grows s (861*(r*C)+C)
  refine ⟨N,?_⟩
  intro n hn S h G hg he
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  exact Nat.le_trans (guarded_range h hg)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 817 (Nat.add_le_add_right he 2)) _)

end
end LangtonsAnt.Picket.Mesh
