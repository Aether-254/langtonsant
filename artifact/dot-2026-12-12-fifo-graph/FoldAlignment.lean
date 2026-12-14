import FoldSurvive

/-!
# Calibrating one vertex, without a global horizon hypothesis

The finite edge chosen from l agrees with its exact transfer once
the preparation returns by B and the true adjacent delay is at
most B. Conversely, on a circuit the chosen delay is already the
true one even without any a priori inequality between B and P.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {B P n i : Nat} {v : Point} {l : List Int}

def Fits (B P : Nat) (l : List Int) := Settled B l ∧ delay P l≤B

theorem test_fits (ht : test v P l=true) (hf : Fits B P l) :
    live B l=true ∧ delay B l=delay P l ∧ rise B l=rise P l ∧ advance B l=advance P l := by
  obtain ⟨hs,hb⟩ := hf
  obtain ⟨hd,_,hl,_⟩ := test_delay ht
  obtain ⟨hh,hp⟩ := hs.unique (test_settled ht (F:=P) (by omega))
  have he : LastEastCrossing (seed B l) 1 (delay P l-1) := by rw [hh];exact hl
  have hu := delay_eq (P:=B) (by omega) he
  rw [Nat.sub_add_cancel hd] at hu
  have ho := (delay_window (show 0<delay B l by omega)).2.2.1
  rw [hu,census,hh,hp] at ho
  have hv := (delay_window hd).2.2.1
  have hx : output B l=output P l := ho.symm.trans hv
  refine ⟨live_iff.mpr ⟨hs,?_,by omega⟩,hu,?_,?_⟩
  · intro j _
    rw [hh]
    obtain ⟨hm,hP⟩ := test_positive ht
    exact ((test_tile ht).lift hP (Int.le_of_lt hm) j).1
  · rw [rise,rise,hx]
  simp only [advance,rise,hx]

theorem test_fits_of_survives (ht : test v P l=true) (h : live B l=true)
    (ha : live B (advance B l)=true) (hs : Survives B (advance B l)) : Fits B P l := by
  obtain ⟨hr,_,hd⟩ := live_iff.mp h
  have hu := prospect_patch (live_prospect h (settled_iff.mpr (live_iff.mp ha).1))
  obtain ⟨hb,he,_⟩ := delay_window hd
  have hi : LastEastCrossing (seed B l) 1 (delay B l-1) := by
    refine ⟨?_,fun j hj => hu.after hs (by omega)⟩
    apply pose_crossing
    · rw [Nat.sub_add_cancel hd];exact he.2
    rw [Nat.sub_add_cancel hd];exact he.1
  have hh := (hr.unique (test_settled ht (F:=P) (by omega))).1
  rw [hh] at hi
  obtain ⟨hp,_,hl,_⟩ := test_delay ht
  refine ⟨hr,?_⟩
  by_cases hv : delay B l<delay P l
  · exact (hl.1.1 (hi.2 _ (by omega))).elim
  omega

theorem circuit_calibrated (h : circuit B l n=some (v,P)) (hi : i≤n) :
    climb B l i=climb P l i ∧ winding B l i=winding P l i ∧
    elapsed B l i=elapsed P l i := by
  have ht := circuit_sound h
  induction i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨ha,hw,he⟩ := ih (by omega)
    have hh := (test_climb ht i).1
    rw [←ha] at hh
    have hg := (circuit_survives h (show i≤n by omega)).1
    obtain ⟨hk,hs⟩ := circuit_survives h hi
    obtain ⟨_,hd,hr,hc⟩ := test_fits hh (test_fits_of_survives hh hg hk hs)
    rw [ha] at hd hr hc
    simp only [climb,winding,elapsed,hd,hr,hc,ha,hw,he,true_and]

theorem circuit_fits (h : circuit B l n=some (v,P)) (hi : i<n) :
    Fits B P (climb P l i) := by
  have he := (circuit_calibrated h (Nat.le_of_lt hi)).1
  have ht := (test_climb (circuit_sound h) i).1
  rw [←he] at ht ⊢
  have hg := (circuit_survives h (Nat.le_of_lt hi)).1
  obtain ⟨hk,hs⟩ := circuit_survives h (show i+1≤n by omega)
  exact test_fits_of_survives ht hg hk hs

#print axioms test_fits
#print axioms test_fits_of_survives
#print axioms circuit_calibrated
#print axioms circuit_fits

end LangtonsAnt.FreshPieces.Fold
