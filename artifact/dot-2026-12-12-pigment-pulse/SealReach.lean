import SealBadge

/-!
# Reading the anchor off the outline

On a far phase-two block the rightmost black cell has coordinate
X+5 and the lowest has coordinate Y−1. This holds for the *whole*
board: every dot of the old perturbation lies in a fixed box,
and any other ink beyond these two edges would be a live-site
violation in the moving strip.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette Fourteen
set_option maxHeartbeats 0
variable {s : State} {p : Point} {X Y : Int} {b : Board}

private theorem start_le {j : Nat} (hj : j≤10) : seedStart j≤j := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 :=
    by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem above {d : Nat × Nat} (m : d∈dots) : d.1<d.2 := by
  simp only [dots,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem reach (mask : SeedMatch X (X+Y-2) b)
    (lo : X+Y-2≤weight p) (hi : weight p≤X+Y+8) (black : b p=true) :
    p.1≤X+5 ∧ Y-1≤p.2 := by
  let i := (p.1-X).toNat
  let j := (weight p-(X+Y-2)).toNat
  have hj : j≤10 := by unfold j;omega
  by_cases on : seedStart j≤i ∧ X≤p.1
  · have e : seedPoint X (X+Y-2) i j=p := by
      apply Prod.ext <;> simp only [seedPoint,i,j,weight] at * <;> omega
    rw [←e,mask _ _ hj on.1] at black
    have m := (dots_iff hj on.1).mpr black
    have l : i<6 := (dots_table.2.2.1 _ m).1
    have k : i<j := above m
    rw [←e]
    simp only [seedPoint]
    omega
  have a : seedStart j≤6 := puppet_table.2.2 ⟨j,by omega⟩
  have c := start_le hj
  unfold i j at *
  unfold weight at lo c a on
  omega

theorem markers (mask : SeedMatch X (X+Y-2) b) :
    b (X+5,Y+2)=true ∧ b (X,Y-1)=true := by
  have present {i j : Nat} (m : (i,j)∈dots) : b (seedPoint X (X+Y-2) i j)=true := by
    obtain ⟨_,hj,st⟩ := dots_table.2.2.1 _ m
    rw [mask _ _ hj st]
    exact (dots_iff hj st).mp m
  constructor
  · rw [show (X+5,Y+2)=seedPoint X (X+Y-2) 5 9 by
      apply Prod.ext <;> simp only [seedPoint] <;> omega]
    exact present (by decide)
  rw [show (X,Y-1)=seedPoint X (X+Y-2) 0 1 by
    apply Prod.ext <;> simp only [seedPoint] <;> omega]
  exact present (by decide)

#print axioms reach
#print axioms markers
end LangtonsAnt.Pigment.Seal
