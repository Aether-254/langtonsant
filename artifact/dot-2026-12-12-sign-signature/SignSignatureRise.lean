import SignSignaturePeriod

/-!
# Signed affine step without running to the last contact

Compute the signed raw read balance in a single primitive block
beginning at U. It agrees with the net Hamming change over every
primitive block starting at or beyond the Hamming onset, even
when the last initial contact is much later than U.
-/

namespace LangtonsAnt.SignTrace.Signature
open Onset (Clocks)
open AffineCheck (march)
open BlackCountBound.Sluice.HueMarks (cost)

def rise (f : FiniteState) (U p : Nat) : Int := march [] (f.run U) p 0

theorem raw_balance (f : FiniteState) (U n : Nat) (z : Int) :
    march [] (f.run U) n z=z+wordGrowthInt n (fun i => readColor f.toState (U+i)) := by
  induction n generalizing U z with
  | zero => simp [march,wordGrowthInt_eq_sum_turnSign]
  | succ n ih =>
    rw [march,raw,next,ih,wordGrowthInt_eq_sum_turnSign,wordGrowthInt_eq_sum_turnSign,
      List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,Int.add_assoc]
    simp only [Function.comp_def,Nat.add_zero]
    have h : (fun i : Nat => turnSign (readColor f.toState (U+i.succ)))=
        fun i => turnSign (readColor f.toState (U+1+i)) := by
      funext i
      rw [show U+i.succ=U+1+i by omega]
    rw [h]

variable {f : FiniteState} {U P u a L p T : Nat} {w v : Point} {d : Int}

theorem unshift (hc : Clocks f.toState f.toState.board u a L p v) (hu : u≤U)
    (r : Nat) (hl : L≤U+r) :
    (cost f.toState (U+r+p):Int)-cost f.toState (U+r)=rise f U p := by
  have hs : ∀ i, readColor f.toState (U+(i+p))=readColor f.toState (U+i) := by
    intro i
    rw [←Nat.add_assoc]
    exact Onset.base (Onset.physical hc.motion) (U+i) (by omega)
  have he : (fun i => signal f.toState.board f.toState (U+r+i))=
      fun i => readColor f.toState (U+(r+i)) := by
    funext i
    rw [←Nat.add_assoc]
    exact (hc.joined.after _ (by omega)).symm
  rw [rise,raw_balance,Int.zero_add,sum,he]
  exact wordGrowthInt_shift_periodic (w:=fun i => readColor f.toState (U+i)) hs r

theorem rise_eq (hc : Clocks f.toState f.toState.board u a L p v) (hu : u≤U)
    (hd : Affine f.toState T p d) : rise f U p=d := by
  rw [←unshift hc hu (T+L) (by omega)]
  exact hd _ (by omega)

theorem attained (hc : Clocks f.toState f.toState.board u a L p v) (hu : u≤U) :
    Affine f.toState a p (rise f U p) := by
  obtain ⟨e,he⟩ := Onset.primitive hc
  rw [rise_eq hc hu he]
  exact he

end LangtonsAnt.SignTrace.Signature
