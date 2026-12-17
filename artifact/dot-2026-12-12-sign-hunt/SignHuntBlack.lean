import SignHuntProbe
import FreshPhases

/-!
# A finite tape detects black first departures

A discovery refers to the first query of a site relative to the
chosen cut, and the pre-flip color of that query. Equal prefixes
have the same discovery offsets even when their poses differ.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {p : Point} {N i j k : Nat}

def Black (s : State) (i : Nat) := FirstVisitAt s i ∧ readColor s i=true

def Found (k : Nat) (s : State) (N : Nat) :=
  ∃ ts : List Nat, ts.Nodup ∧ ts.length=k ∧ ∀ i ∈ ts, i<N ∧ Black s i

theorem first_bits (he : ∀ j, j<N → readColor s j=readColor z j) (hi : i<N) :
    FirstVisitAt s i ↔ FirstVisitAt z i := by
  have hh : ∀ j, j<N → readColor s (0+j)=readColor z j :=
    fun j hj => by rw [Nat.zero_add]; exact he j hj
  have hx (j : Nat) (hj : j<i) :
      (run s i).pos=(run s j).pos ↔ (run z i).pos=(run z j).pos := by
    have ht := observe hh (show j+(i-j)≤N by omega)
    rwa [Nat.zero_add,Hit,Hit,Delta.Same,Delta.Same,Nat.add_sub_cancel' (by omega : j≤i)] at ht
  constructor
  · exact fun h j hj heq => h j hj ((hx j hj).mpr heq.symm).symm
  · exact fun h j hj heq => h j hj ((hx j hj).mp heq.symm).symm

theorem same (he : ∀ i, i<N → readColor s i=readColor z i) (hi : i<N) :
    Black s i ↔ Black z i := by
  rw [Black,Black,first_bits he hi,he i hi]

theorem found_probe (k : Nat) : Probe (Found k) := by
  constructor
  · rintro z i j hi ⟨ts,ht,hl,hb⟩
    exact ⟨ts,ht,hl,fun t hp => ⟨Nat.lt_of_lt_of_le (hb t hp).1 hi,(hb t hp).2⟩⟩
  intro s z N he
  constructor
  · rintro ⟨ts,ht,hl,hb⟩
    exact ⟨ts,ht,hl,fun t hp => ⟨(hb t hp).1,(same he (hb t hp).1).mp (hb t hp).2⟩⟩
  rintro ⟨ts,ht,hl,hb⟩
  exact ⟨ts,ht,hl,fun t hp => ⟨(hb t hp).1,(same he (hb t hp).1).mpr (hb t hp).2⟩⟩

theorem Black.at_cut (h : Black s i) : s.board (run s i).pos=true := by
  have hm : (run s i).pos ∉ Trim.visits s i := by
    intro hv
    obtain ⟨j,hj,he⟩ := visit_iff.mp hv
    exact h.1 j hj he
  exact (unchanged hm).symm.trans h.2

theorem Black.site (h : Black s i) : Used s (run s i).pos := ⟨⟨i,rfl⟩,h.at_cut⟩

theorem Black.distinct (hi : Black s i) (hj : Black s j) (hne : i≠j) :
    (run s i).pos ≠ (run s j).pos := by
  by_cases he : i<j
  · exact hj.1 i he
  exact Ne.symm (hi.1 j (by omega))

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
