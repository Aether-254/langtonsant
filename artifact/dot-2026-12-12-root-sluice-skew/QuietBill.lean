import QuietStartLaw

/-!
# Partial shifts of the black eviction stream

A bill of length n counts misses over [a,a+n) and evictions over
[a+p,a+p+n). For 0≤p≤W mod 4 and W>p it is exactly the usual
event count at effective width W−p. For 0<W=p<4 it is n, not
an appeal to a zero-width cache theorem.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Skew
open Pigment.Ledger (Covered)
open Start (peak)
open Lexicon (mark)
open Lag (round)

def bill (s : State) (W a n p : Nat) :=
  missCount s W a n+evictionCount s W (a+p) n

variable {s : State} {W a n p : Nat}

theorem reduce (hp : p≤W%4) (hu : p<W) (s : State) (a n : Nat) :
    bill s W a n p=(mark s (W-p) a n : Int) := by
  have hh : p≤(W-p+p)%4 := by rwa [Nat.sub_add_cancel (by omega : p≤W)]
  have ht := evictions (by omega : 0<W-p) hh s a n
  have hm := misses hh s a n
  rw [Nat.sub_add_cancel (by omega : p≤W)] at ht hm
  rw [bill,ht,hm,Lexicon.events]

theorem small (hW : 0<W) (hu : W<4) (s : State) (a n : Nat) :
    bill s W a n W=(n : Int) :=
  Lag.small_pair hW hu s a n

theorem less (hp : p≤W%4) (a : Nat) : peak (W-p) a+p=peak W a := by
  have he : round (W-p)=round W := by unfold round;omega
  rw [rounded (W-p) a,rounded W a,he]
  omega

theorem paid (hp : p≤W%4) (a : Nat) : p≤peak W a := by
  have := less hp a
  omega

theorem cutoff (hW : 0<W) (hp : p≤W%4) (hz : bill s W a n p=0) :
    n+p≤peak W a := by
  by_cases hu : p<W
  · rw [reduce hp hu] at hz
    have hu' := Start.upper (s:=s) (by omega : 0<W-p)
      (by omega : mark s (W-p) a n=0)
    have := less hp a
    omega
  rw [show p=W by omega,small hW (by omega)] at hz
  rw [shallow hW (by omega)]
  omega

theorem witness (hW : 0<W) (hp : p≤W%4) (hn : n+p≤peak W a) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤a ∧
      Covered f a ∧ bill f.toState W a n p=0 := by
  by_cases hu : p<W
  · have := less hp a
    obtain ⟨f,hd,hl,hc,hz⟩ := (Start.finite (by omega : 0<W-p)).mpr
      (by omega : n≤peak (W-p) a)
    refine ⟨f,hd,hl,hc,?_⟩
    rw [reduce hp hu,hz,Int.natCast_zero]
  obtain ⟨f,hd,hl,hc,_⟩ := Start.witness hW a
  refine ⟨f,hd,hl,hc,?_⟩
  rw [shallow hW (by omega)] at hn
  rw [show p=W by omega,small hW (by omega),show n=0 by omega,Int.natCast_zero]

theorem threshold (hW : 0<W) (hp : p≤W%4) :
    (∃ s : State, bill s W a n p=0) ↔ n≤peak W a-p := by
  have := paid hp a
  constructor
  · rintro ⟨s,hz⟩
    have := cutoff hW hp hz
    omega
  · intro hn
    obtain ⟨f,_,_,_,hz⟩ := witness hW hp (by omega : n+p≤peak W a)
    exact ⟨_,hz⟩

end LangtonsAnt.BlackCountBound.Sluice.Skew
