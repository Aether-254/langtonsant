import WedgeRims
import GapResidues

/-! A nonstandard translated diagonal tail must hit each seventeen-column
lower window, and each eighteen-column upper window, modulo its drift. -/
namespace LangtonsAnt.Oblique.Wedge
open DiagonalStrip
open Gap (sample cover)

variable {s : State} {B m : Int} {P S T : Nat} {good : Nat → Bool}

theorem residues (htab : Corner.Safe good) (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) (c : Int) :
    (∃ i < P, ∃ a : Nat, a < 17 ∧ (run s (S+T+i)).pos.1%m = (c+a)%m ∧
      weight (run s (S+T+i)).pos = B) ∧
    (∃ i < P, ∃ a : Nat, a < 18 ∧ (run s (S+T+i)).pos.1%m = (c+6+a)%m ∧
      weight (run s (S+T+i)).pos = B+14) := by
  let U := S+T
  obtain ⟨A,hA⟩ := far_rims htab (S := U) hf (B := B) (fun t ht => hs t (by unfold U at ht; omega)) hn
  let X := A+(c+6-A)%m
  have hx : A ≤ X := by
    unfold X
    have := Int.emod_nonneg (c+6-A) (by omega : m ≠ 0)
    omega
  have he : X%m = (c+6)%m := by
    unfold X
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show A+(c+6-A)=c+6 by omega]
  let k := (X+17-(run s U).pos.1).toNat
  have heast : X+17 ≤ (run s (U+P*k)).pos.1 := by
    have hg := x_period_blocks (s:=s) (T:=U) (P:=P) (m:=m)
      (fun t ht => congrArg Prod.fst (hh t (by unfold U at ht; omega)).1) k 0
    simp only [Nat.add_zero] at hg
    have hl := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (by omega : 0 ≤ (k:Int))
    rw [Int.mul_one] at hl
    unfold k at *
    omega
  obtain ⟨⟨i,hi,_,hix,hiy,hiz⟩,⟨j,hj,_,hjx,hjy,hjz⟩⟩ := hA X hx (P*k) heast
  have lift (t : Nat) (ht : U ≤ t) (a : Int) (hlo : X+a ≤ (run s t).pos.1)
      (n : Nat) (hhi : (run s t).pos.1 < X+a+n) :
      ∃ i < P, ∃ d : Nat, d < n ∧ (run s (U+i)).pos.1%m = (c+6+a+d)%m ∧
        weight (run s (U+i)).pos = weight (run s t).pos := by
    obtain ⟨u,hu,hval,hwt⟩ := sample hh hp U (by unfold U; omega) (t-U)
    rw [show U+(t-U)=t by omega] at hval hwt
    let d := ((run s t).pos.1-(X+a)).toNat
    refine ⟨u,hu,d,by unfold d; omega,?_,hwt⟩
    rw [hval,show (run s t).pos.1=X+(a+d) by unfold d; omega,
      Int.add_emod X (a+d),he,←Int.add_emod,←Int.add_assoc]
  constructor
  · have hv := lift i hi (-6) (by omega) 17 (by omega)
    rw [show c+6+ -6=c by omega,hiz] at hv
    exact hv
  · have hv := lift j hj 0 (by omega) 18 (by omega)
    rw [Int.add_zero,hjz] at hv
    exact hv

theorem periodic_counts (htab : Corner.Safe good) (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ 17*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ 18*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length := by
  constructor
  · apply cover hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,d,hd,hx,hy⟩ := (residues htab hf hm hp hh hs hn c).1
    exact ⟨i,hi,d,hd,hx,decide_eq_true hy⟩
  · apply cover hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,d,hd,hx,hy⟩ := (residues htab hf hm hp hh hs hn (c-6)).2
    rw [Int.sub_add_cancel] at hx
    exact ⟨i,hi,d,hd,hx,decide_eq_true hy⟩

end LangtonsAnt.Oblique.Wedge
