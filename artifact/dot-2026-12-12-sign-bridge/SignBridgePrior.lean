import SignTraceLocal
import ActiveFocus

/-!
# Older visits to future-used ink

Used includes a query at the current step. The prior visit is strictly
earlier. We do not assume all initially black sites have finite last
visits, or that the orbit leaves any fixed point.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

theorem supply : Supply s ↔ Delta.ActiveFinite s := by
  constructor
  · rintro ⟨X,hx⟩
    exact ⟨X,fun i hi => (hx.mem _).mpr ⟨⟨i,rfl⟩,hi⟩⟩
  rintro ⟨X,hx⟩
  apply Supply.of_cover (xs:=X)
  rintro p ⟨⟨i,rfl⟩,hh⟩
  exact hx i hh

theorem hold (ha : a≤b) (hh : ∀ k, a≤k → k<b → (run s k).pos≠p) :
    (run s b).board p=(run s a).board p := by
  have h : p∉Trim.visits (run s a) (b-a) := by
    intro he
    obtain ⟨k,hk,hu⟩ := visit_iff.mp he
    rw [←run_add] at hu
    exact hh _ (by omega) (by omega) hu
  have hm := unchanged h
  rwa [←run_add,Nat.add_sub_cancel' ha] at hm

theorem prior (hd : Soon (run s T) N) (hn : T+N≤n) (hu : Used (run s n) p) :
    ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p := by
  apply Classical.byContradiction
  intro hx
  have hb := hold (s:=s) (p:=p) (show T≤n by omega)
    (fun k hk hl he => hx ⟨_,hk,hl,he⟩)
  obtain ⟨⟨k,hk⟩,hh⟩ := hu
  have hv : Scanned (run s T) p := by
    refine ⟨n+k-T,?_⟩
    rw [←run_add,show T+(n+k-T)=n+k by omega,run_add,hk]
  obtain ⟨i,hi,he⟩ := visit_iff.mp (hd p ⟨hv,hb.symm.trans hh⟩)
  rw [←run_add] at he
  exact hx ⟨_,by omega,by omega,he⟩

theorem eventually_prior (hs : Supply s) (T : Nat) :
    ∃ B, ∀ n p, B≤n → Used (run s n) p → ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p := by
  obtain ⟨N,hd⟩ := deadline (hs.later T)
  exact ⟨T+N,fun _ _ hn => prior hd hn⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge
