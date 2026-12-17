import SignRecallGeometry

/-!
# Simultaneous rises at a site and one incident directed edge

A fixed site phase and a fixed offset 0 (outgoing) or 1 (incoming)
work before all cutoffs and all age requests. Both incident arc
phases eventually miss every fixed threshold; only the selected
offset is required to witness the rises.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

def back (P r : Nat) := (r+(P-1)%P)%P

theorem phase_back (hp : 0<P) (hj : 0<j) (hm : j%P=r) :
    (j-1)%P=back P r := by
  unfold back
  rw [← Nat.add_mod_right (j-1) P,show j-1+P=j+(P-1) by omega,Nat.add_mod,hm]

theorem phase_next (hp : 0<P) (hr : r<P) : (back P r+1)%P=r := by
  unfold back
  rw [Nat.mod_eq_of_lt (by omega : P-1<P),Nat.mod_add_mod,show r+(P-1)+1=r+P by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem both (hp : 0<P) (hr : r<P) (hc : Cold (Edge.node s) P r) :
    Cold (Edge.arc s) P r ∧ Cold (Edge.arc s) P (back P r) := by
  constructor
  · intro d
    obtain ⟨T,ht⟩ := hc d
    refine ⟨T+d+1,?_⟩
    intro j hj hm he
    exact ht j (by omega) hm ((adjacent (by omega : d<j)).mpr (.inr he))
  intro d
  obtain ⟨T,ht⟩ := hc d
  refine ⟨T+d,?_⟩
  intro j hj hm he
  have hm' : (j+1)%P=r := by
    rw [←Nat.mod_add_mod,hm,phase_next hp hr]
  exact ht (j+1) (by omega) hm' ((adjacent (by omega : d<j+1)).mpr (.inl he))

theorem incident (h : Rise (Edge.node s) P i j) (hi : 0<i) :
    Rise (Edge.arc s) P i j ∨ Rise (Edge.arc s) P (i-1) (j-1) := by
  have hj := h.1.order
  have hn := h.2
  rw [adjacent (by omega : j-i<j+P)] at hn
  rcases Edge.exactly_one (site.mp h.1) hi with ⟨he,_⟩|⟨he,_⟩
  · refine .inr ⟨edge.mpr he,?_⟩
    rw [show j-1+P=j+P-1 by omega,show j-1-(i-1)=j-i by omega]
    exact fun hh => hn (.inl hh)
  exact .inl ⟨edge.mpr he,fun hh => hn (.inr hh)⟩

def Joint (s : State) (P r k : Nat) :=
  ∀ B d, ∃ i j, B<i ∧ d<j-i ∧ j%P=r ∧
    Rise (Edge.node s) P i j ∧ Rise (Edge.arc s) P (i-k) (j-k)

theorem fixed_offset (h : Losses (Edge.node s) P r) :
    Joint s P r 0 ∨ Joint s P r 1 := by
  by_cases hu : Joint s P r 0
  · exact .inl hu
  right
  intro B d
  apply Classical.byContradiction
  intro hh
  apply hu
  intro C e
  obtain ⟨i,j,hi,hd,hr,he⟩ := h (max B C+1) (max d e)
  rcases incident he (by omega) with hf|hf
  · exact ⟨i,j,by omega,by omega,hr,he,hf⟩
  exact False.elim (hh ⟨i,j,by omega,by omega,hr,he,hf⟩)

theorem simultaneous (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    (¬∃ U v, HighwayFrom s U P v) ↔
    ∃ r, r<P ∧ Cold (Edge.node s) P r ∧ Cold (Edge.arc s) P r ∧
      Cold (Edge.arc s) P (back P r) ∧ (Joint s P r 0 ∨ Joint s P r 1) := by
  rw [site_escapes hs h hp]
  constructor
  · rintro ⟨r,hr,hc,hu⟩
    obtain ⟨h₀,h₁⟩ := both hp hr hc
    exact ⟨r,hr,hc,h₀,h₁,fixed_offset hu⟩
  rintro ⟨r,hr,hc,_,_,hu⟩
  refine ⟨r,hr,hc,?_⟩
  intro B d
  rcases hu with hu|hu <;>
    obtain ⟨i,j,hi,hd,hm,he,_⟩ := hu B d <;>
    exact ⟨i,j,by omega,hd,hm,he⟩

end LangtonsAnt.SignTrace.Grid.Local.Recall
