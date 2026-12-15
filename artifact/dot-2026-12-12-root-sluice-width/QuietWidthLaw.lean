import QuietSlope
import LagLexicon

/-!
# Exact unit increments between successive multiples of four

For W=V+r with V divisible by four and r<4, misses have the
width-V timestamps while evictions have those timestamps plus
r. Trimming a quiet W-window therefore yields a quiet V-window
with n−r transitions. At V=0 use the shallow paired identity,
not a cache theorem at width zero.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open Exact (Q restricted)
open Lexicon (mark)
open Lag (round paired)

variable {s : State} {V W a n r C : Nat}

theorem clip (h : V%4=0) (hr : r<4) :
    round (V+r)=V ∧ (V+r)%4=r := by
  unfold round
  omega

theorem shrink (hv : 0<round W) (ha : round W≤a)
    (hz : mark s W a n=0) :
    mark s (round W) a (n-W%4)=0 := by
  have ht := Lag.trim s W a n
  rw [Lag.pair_pos hv ha,←Lexicon.events,hz] at ht
  omega

theorem upper (hW : 0<W) (ha : round W≤a) (hz : mark s W a n=0) :
    n≤Q (round W)+W%4 := by
  by_cases hv : 0<round W
  · have := Exact.bounded hv ha (shrink hv ha hz)
    omega
  have ht := Lag.trim s W a n
  rw [Lag.pair_zero hW (by omega),←Lexicon.events,hz] at ht
  omega

theorem law (W : Nat) : Q W=Q (round W)+W%4 := by
  have h := Lag.clip W
  by_cases hw : 0<W
  · obtain ⟨f,_,_,_,_,_,_,hz,_⟩ := Exact.witness hw
    have hu := upper hw (by omega : round W≤W) hz
    have hl := monotone (by omega : round W≤W)
    omega
  rw [show W=0 by omega]
  rfl

theorem aligned (hv : V%4=0) (hr : r<4) : Q (V+r)=Q V+r := by
  rw [law (V+r),(clip hv hr).1,(clip hv hr).2]

theorem small (h : W<4) : Q W=W := by
  have ht := aligned (V:=0) (by decide) h
  rwa [Nat.zero_add,origin,Nat.zero_add] at ht

theorem price (W : Nat) : Exact.price W=Exact.price (round W)+W%4 := by
  rw [Exact.price,Exact.price,law W]
  omega

theorem restricted_upper (hV : 0<V) (hv : V%4=0) (hr : r<4) (C : Nat) :
    restricted (V+r) C ≤ restricted V (C+r)+r := by
  have hp : 0<V+r := by omega
  obtain ⟨f,_,hl,_,hz⟩ := covered hp C
  have he := clip hv hr
  have ht := shrink (W:=V+r) (by omega) (by omega : round (V+r)≤V+r) hz
  rw [he.1,he.2] at ht
  have hb : (f.run r).black.length≤C+r :=
    Nat.le_trans (future f r) (Nat.add_le_add_right hl _)
  have hg := Exact.restricted_bound f hV hb
    (by rwa [Nat.add_comm r V] : mark f.toState V (r+V) (restricted (V+r) C-r)=0)
  omega

end LangtonsAnt.BlackCountBound.Sluice.Width
