import SignRecallRise

/-!
# Full reset geometry via either site ages or directed-arc ages

The equivalences with the reset metric need no finite support.
Finite active supply enters only for physical translation.
For the cap characterization one must keep both hypotheses:
positive period and stability for each fixed horizon.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

theorem edge_geometry :
    (∃ T, Exact (Edge.arc s) P T) ↔ ∃ T, Equal s s T (T+P) := by
  rw [←keeps_iff,←Edge.geometry]
  exact ⟨fun ⟨T,ht⟩ => ⟨T,fun i j hi he => ht i j hi (edge.mpr he)⟩,
    fun ⟨T,ht⟩ => ⟨T,fun i j hi he => ht i j hi (edge.mp he)⟩⟩

theorem Exact.forward (h : Exact (Edge.node s) P T) : Forward s T P := by
  have hx (i j : Nat) (hi : T≤i) (ho : i≤j) (he : Edge.node s i=Edge.node s j) :
      Edge.node s (i+P)=Edge.node s (j+P) := by
    have hu : Kept (Edge.node s) P (j+1) T :=
      fun a b ha _ => h.keeps a b ha
    exact hu.all hi ho (by omega) he
  intro i j hi hj he
  rcases Nat.le_total i j with hl|hl
  · exact hx i j hi hl he
  exact (hx j i hj hl he.symm).symm

theorem site_geometry :
    (∃ T, Exact (Edge.node s) P T) ↔ ∃ T, Equal s s T (T+P) := by
  rw [←metric]
  constructor
  · rintro ⟨T,ht⟩
    exact ⟨T,ht.forward⟩
  rintro ⟨T,ht⟩
  apply keeps_iff.mp
  refine ⟨T,?_⟩
  intro i j hi he
  have := he.order
  exact ht i j hi (by omega) he.same

theorem edge_period (hs : Supply s) :
    (∃ T, NoOlder (Edge.arc s) P T) ↔ ∃ U v, HighwayFrom s U P v :=
  no_older_iff.trans (edge_geometry.trans (metric.symm.trans (criterion (Bridge.supply.mp hs))))

theorem site_period (hs : Supply s) :
    (∃ T, NoOlder (Edge.node s) P T) ↔ ∃ U v, HighwayFrom s U P v :=
  no_older_iff.trans (site_geometry.trans (metric.symm.trans (criterion (Bridge.supply.mp hs))))

theorem edge_cap (h : Stable s P) (hp : 0<P) :
    Capped (Edge.arc s) ↔ ∃ T, Equal s s T (T+P) :=
  Iff.trans ⟨(edge_local.mp h).exact,fun ⟨_,ht⟩ => ht.capped hp⟩ edge_geometry

theorem site_cap (h : Stable s P) (hp : 0<P) :
    Capped (Edge.node s) ↔ ∃ T, Equal s s T (T+P) :=
  Iff.trans ⟨(site_local.mp h).exact,fun ⟨_,ht⟩ => ht.capped hp⟩ site_geometry

theorem site_escapes (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    (¬∃ U v, HighwayFrom s U P v) ↔
    ∃ r, r<P ∧ Cold (Edge.node s) P r ∧ Losses (Edge.node s) P r := by
  rw [←site_period hs,no_older_iff]
  exact losses hp (site_local.mp h)

theorem edge_escapes (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    (¬∃ U v, HighwayFrom s U P v) ↔
    ∃ r, r<P ∧ Cold (Edge.arc s) P r ∧ Losses (Edge.arc s) P r := by
  rw [←edge_period hs,no_older_iff]
  exact losses hp (edge_local.mp h)

end LangtonsAnt.SignTrace.Grid.Local.Recall
