import SignKinkGuard
import SignTraceSignature

/-!
# The contact and physical clocks of shifted orbits

Both times are measured from a new zero at 7377+r. No
primitive-period search on a simulated prefix is needed.
-/

namespace LangtonsAnt.SignTrace.Kink
open Oblique.Clock (Fundamental first_clock)
open Onset (Clocks)

variable {s : State} {T U P u a L p r : Nat} {w v : Point}

theorem transport (h : HighwayFrom (run s T) U P w) : HighwayFrom s (T+U) P w := by
  intro i hi
  obtain ⟨j,hj⟩ := Nat.le.dest (show T≤i by omega)
  have he := h j (by omega)
  rw [←run_add,←run_add,←Nat.add_assoc,hj] at he
  exact he

theorem shifted (hc : Fundamental s u p v) (ht : T≤u) :
    Fundamental (run s T) (u-T) p v := by
  refine ⟨hc.pos,?_,?_,?_⟩
  · intro i hi
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact hc.shift (T+i) (by omega)
  · intro j Q z hq hh
    have := hc.entry _ _ _ hq (transport hh)
    omega
  intro j Q z hq hh
  exact hc.least _ _ _ hq (transport hh)

theorem motion (hr : r<8) : Fundamental (seed r) (2600-r) 104 (-2,-2) := by
  rw [seed,show 2600-r=9977-(7377+r) by omega]
  exact shifted first_clock (by omega)

theorem finite (r : Nat) : FiniteSupport (seed r).board :=
  finiteSupport_run blank finiteBlank.finiteSupport _

theorem contact_eq (hr : r<8)
    (h : Clocks (seed r) (seed r).board u a L p v) : L=2600-r := by
  have hh := last hr
  have hb : (seed r).board (run (seed r) (2599-r)).pos=true := by
    unfold seed
    rw [←run_add,show 7377+r+(2599-r)=9976 by omega]
    exact hh.1
  have hu := h.joined.first (2600-r) (by
    intro i hi
    rw [Onset.white,seed,←run_add]
    exact hh.2 _ (by omega))
  by_cases hl : L≤2599-r
  · rw [Onset.contact h hl] at hb
    contradiction
  omega

theorem cancellation (hr : r<8) :
    ∃ a, a<2600-r ∧ Clocks (seed r) (seed r).board (2600-r) a (2600-r) 104 (-2,-2) := by
  obtain ⟨a,L,h⟩ := Onset.clocks (motion hr) (finite _)
  have he := contact_eq hr h
  subst L
  exact ⟨a,(Onset.comparison h).2.2 (by omega) rfl,h⟩

end LangtonsAnt.SignTrace.Kink
