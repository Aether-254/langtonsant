import QuietEarlyDelay

/-!
# The exact startup profile also has the residue law

When W=V+r, V divisible by four and r<4, the startup peak at
each fixed a increases by r. For a≤V, a covered maximizing
V-witness stays quiet for r additional transitions at width W.
For a≥V monotonicity and the full-width upper bound agree.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Skew
open Start (peak credit)
open Lexicon (mark)
open Exact (Q Stored)
open Lag (round)

variable {s : State} {V W a n r : Nat}

theorem trim (hV : 0<V) (hv : V%4=0) (hr : r<4)
    (hz : mark s (V+r) a n=0) : mark s V a (n-r)=0 := by
  have ht := Lag.trim s (V+r) a n
  rw [(Width.clip hv hr).2,aligned hV hv hr,←Lexicon.events,hz] at ht
  omega

theorem up (hV : 0<V) (hv : V%4=0) (hr : r<4) (a : Nat) :
    peak (V+r) a ≤ peak V a+r := by
  obtain ⟨f,_,_,_,_,hz⟩ := Start.witness (W:=V+r) (by omega) a
  have ht := Start.upper hV (trim hV hv hr hz)
  omega

theorem down (hV : 0<V) (hv : V%4=0) (hr : r<4) (ha : a≤V) :
    peak V a+r ≤ peak (V+r) a := by
  have hW : 0<V+r := by omega
  obtain ⟨f,_,_,hc,_,hz⟩ := Start.witness hV a
  have hs : Stored f.toState (V+r) a := Start.stored (by omega) hc
  apply Start.upper hW (s:=f.toState)
  apply (Stored.quiet hW hs).mpr
  intro i hi
  by_cases ht : i<r
  · exact Start.empty _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
  have hp : r≤(V+r)%4 := Nat.le_of_eq (Width.clip hv hr).2.symm
  apply Classical.byContradiction
  intro h
  rw [show a+(r+j)=a+j+r by omega] at h
  exact (leave hV hp _ _).mp h (Lexicon.empty hz (by omega : j<peak V a)).2

theorem zero (a : Nat) : peak 0 a=0 := by
  rw [Start.filled (Nat.zero_le _),Width.origin]

theorem shallow (hW : 0<W) (hu : W<4) (a : Nat) : peak W a=W := by
  have hm := Start.mono hW (Nat.zero_le a)
  have hl := Start.uncovered W 0
  have hh := Start.uniform hW a
  rw [Width.small hu] at hh
  omega

theorem law (hv : V%4=0) (hr : r<4) (a : Nat) : peak (V+r) a=peak V a+r := by
  by_cases hV : 0<V
  · apply Nat.le_antisymm (up hV hv hr a)
    by_cases ha : a≤V
    · exact down hV hv hr ha
    have hl := down hV hv hr (Nat.le_refl V)
    have hh := Start.mono (W:=V+r) (by omega) (by omega : V≤a)
    rw [Start.filled (Nat.le_refl V)] at hl
    rw [Start.filled (by omega : V≤a)]
    omega
  rw [show V=0 by omega,Nat.zero_add,zero,Nat.zero_add]
  by_cases hp : 0<r
  · exact shallow hp hr a
  rw [show r=0 by omega,zero]

theorem rounded (W a : Nat) : peak W a=peak (round W) a+W%4 := by
  have hh := law (Lag.clip W).1 (Nat.mod_lt W (by decide : 0<4)) a
  rwa [(Lag.clip W).2] at hh

theorem same_credit (W a : Nat) : credit W a=credit (round W) a := by
  rw [credit,credit,Width.law W,rounded W a]
  omega

theorem plateau (ha : round W≤a) : peak W a=Q W := by
  rw [rounded,Start.filled ha,Width.law W]

end LangtonsAnt.BlackCountBound.Sluice.Skew
