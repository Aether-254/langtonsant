import BasinLacePrice
import BasinLaceWindow

/-!
# Combined arbitrary-background consequences of the two sets of plans

`Checked` supplies the shorter intermediate rates. The separate
`Oct.Checked` supplies the twelve-column final rate. No additional
numerical, excursion, or contamination-rate hypothesis is implicit.
-/
namespace LangtonsAnt.Basin.Lace
open Spray Screen Ripple.Fibre

variable {s : State} {N : Nat} {X : Int} {L : List Point}

theorem Checked.fresh (a : Checked) (o : Oct.Checked)
    (hs : s.pos.1<X) (hc : Clear s X) (hL : Covers s N L) :
    work ((run s N).pos.1-X).toNat ≤ amount L X ((run s N).pos.1-X).toNat := by
  by_cases he : (run s N).pos.1≤X
  · simp [show ((run s N).pos.1-X).toNat=0 by omega,work]
  rw [←Oct.cash_value]
  let g := fun (_ : Int) (_ : Nat) => 0
  have hz : charged (bill L) g=bill L := by
    funext z
    simp [charged,g]
  rw [←hz]
  apply a.settle o (N:=N) _ hs (by omega)
  intro z hz
  refine ⟨fun h => h.charge hL (Nat.le_refl _),?_⟩
  rintro w ⟨i,hi,hl,_,hb⟩
  rw [hc _ (by omega)] at hb
  contradiction

theorem Checked.any_window (a : Checked) (o : Oct.Checked) (s : State) (i n : Nat) :
    8*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+31*initiallyBlack (run s i) n+32 := by
  rw [run_add]
  have hh := a.displacement o (run s i) n
  have := Wing.projected_le (run s i) n 0 n
  unfold Spray.travel at hh
  omega

end LangtonsAnt.Basin.Lace
