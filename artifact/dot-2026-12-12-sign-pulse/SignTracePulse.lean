import SignPulseEdges
import SignPulseRewind

/-!
# Exact range and primitive period of the standard reset signal

The short exceptional delay 172 is skipped. Every other integer
from 153 through 252 occurs in one cycle. A unique minimum marks
phase 32, the source of the exceptional +100 deadline jump.
-/

namespace LangtonsAnt.SignTrace.Pulse
open Signature (Profile Certified)
open Shifts (relative)

def slot (d : Nat) :=
  if d≤160 then 185-d
  else if d≤168 then 184-d
  else if d≤171 then 182-d
  else if d≤183 then 183-d else 287-d

theorem attained {d : Nat} (h : 153≤d ∧ d≤252 ∧ d≠172) :
    slot d<104 ∧ lag (slot d)=d := by
  have hs : slot d<104 := by
    unfold slot
    repeat' first | omega | split
  refine ⟨hs,?_⟩
  rw [lag,Nat.mod_eq_of_lt hs,slot]
  repeat' split
  all_goals rw [cut]
  repeat' first | omega | split

theorem spectrum (d : Nat) :
    (∃ i, i<104 ∧ lag i=d) ↔ 153≤d ∧ d≤252 ∧ d≠172 := by
  constructor
  · rintro ⟨i,_,rfl⟩
    exact range_lag _
  exact fun hh => ⟨_,attained hh⟩

theorem minimum (n : Nat) : lag n=153 ↔ n%104=32 := by
  rw [lag,cut]
  repeat' first | omega | split

theorem exact_period (T Q : Nat) :
    (∀ n, T≤n → lag (n+Q)=lag n) ↔ 104∣Q := by
  constructor
  · intro h
    have he := h (32+104*T) (by omega)
    have hm := (minimum _).mpr (show (32+104*T)%104=32 by omega)
    rw [hm,minimum] at he
    exact Nat.dvd_of_mod_eq_zero (by omega)
  rintro ⟨k,rfl⟩ n _
  rw [lag,lag,show (n+104*k)%104=n%104 by omega]

variable {f : FiniteState} {r : Profile} {U t : Nat} {v : Point}

theorem edge_at (hr : Certified f r) (hs : StandardHighwayFrom f.toState U v) (ht : r.u≤t) :
    (Delta.deadline f r (t+1):Int)-Delta.deadline f r t=code (phase U t) := by
  rw [Delta.deadline,Delta.deadline,(entire hr hs ht).2,
    (entire hr hs (by omega : r.u≤t+1)).2]
  have hj := formula (phase U t)
  rw [Nat.mod_eq_of_lt (by unfold phase;omega : phase U t<104),jump] at hj
  have he : lag (phase U t+1)=lag (phase U (t+1)) := by
    unfold phase lag
    rw [Nat.mod_mod,show ((t+(104-U%104))%104+1)%104=(t+1+(104-U%104))%104 by omega]
  rw [he] at hj
  omega

theorem blank_edge (t : Nat) (ht : 9977≤t) :
    Delta.EndAt blank t (t+lag (phase 10000 t)) := by
  have hh : HighwayFrom blank t 104 (-2,-2) :=
    fun i hi => Oblique.Clock.first_clock.shift i (by omega)
  exact rewind Oblique.Clock.first_standard hh (by decide)

end LangtonsAnt.SignTrace.Pulse
