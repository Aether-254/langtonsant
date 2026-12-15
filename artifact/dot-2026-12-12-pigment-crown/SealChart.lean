import SealShadow
import SealRepeat

/-!
# From the four-block retrospective to a fixed silhouette

A chart is checked once at the origin. A matching report sees the
whole of columns −1 and 0 and row 0, as well as the live region.
It need not see the rest of the board. The hypothesis on the
initial three lines excludes arbitrary old ink outside the strip.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {s : State} {k : Nat} {ps : List Point}

structure Chart (ps : List Point) : Prop where
  pass : badge 0 0 ps=true
  band : ∀ p∈ps, -2≤weight p ∧ weight p≤8
  left : tint 104 (-2) 0 4=true ↔ rel (-2) 0∈ps
  near : ∀ j : Fin 11, tint 104 (-1) j.val 4=true ↔ rel (-1) j.val∈ps
  main : ∀ j : Fin 11, tint 104 0 j.val 4=true ↔ rel 0 j.val∈ps

theorem Chart.live {b : Board} (c : Chart ps) (m : SeedMatch 0 (-2) b) :
    Field b 0 0 ps := by
  let a : Board := fun p => decide (p∈ps)
  have g : Field a 0 0 ps := fun _ _ _ _ => by simp [a]
  have ma : SeedMatch 0 (-2) a := (paint_iff g).mp (Bool.and_eq_true_iff.mp c.pass).2
  intro i j hj start
  have eq := (m i j hj start).trans (ma i j hj start).symm
  change b (seedPoint 0 (-2) i j)=true ↔ _
  rw [eq]
  exact g _ _ hj start

private theorem row_live {j : Nat} (hj : j≤10) : seedStart j≤j-2 := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 :=
    by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Track.clean (h : Track s) (old : Fresh s 0 0)
    (finish : (run s (104*k)).pos=(0,0)) (p : Point) (l : Lines 0 0 p)
    (ink : (run s (104*k)).board p=true) : -2≤weight p ∧ weight p≤8 := by
  by_cases hit : ∃ i<104*k, (run s i).pos=p
  · obtain ⟨i,_,e⟩ := hit
    have m := seed_stays h.heading h.matches i
    rw [e] at m
    have a := (h.blocks k).2.symm.trans finish
    obtain ⟨_,x,y,_⟩ := m
    simp only [Prod.mk.injEq,weight] at a x y ⊢
    omega
  have eq := TraceHull.untouched s (104*k) p (fun i hi e => hit ⟨i,hi,e⟩)
  rw [eq,old.white _ l] at ink
  contradiction

theorem Chart.visible (c : Chart ps) (h : Track s) (old : Fresh s 0 0)
    (finish : (run s (104*(k+4))).pos=(0,0)) :
    Reports (run s (104*(k+4))).board 0 0 ps := by
  have mask := (h.blocks (k+4)).1.matches
  rw [finish] at mask
  have g := c.live mask
  refine ⟨?_,g⟩
  intro p on
  by_cases inband : -2≤weight p ∧ weight p≤8
  · let j := (weight p+2).toNat
    have hj : j≤10 := by unfold j;omega
    have eq : p=rel p.1 j := by
      apply Prod.ext <;> simp only [rel,j,weight] at * <;> omega
    by_cases west : p.1= -1
    · rw [eq,west,h.rear hj (by omega) _ finish]
      exact c.near ⟨j,by omega⟩
    by_cases main : p.1=0
    · rw [eq,main,h.rear hj (by omega) _ finish]
      exact c.main ⟨j,by omega⟩
    have row : p.2=0 := by unfold Lines at on;omega
    by_cases edge : p.1= -2
    · have z : j=0 := by unfold j weight;omega
      rw [eq,edge,z,h.rear (by decide) (by omega) _ finish]
      exact c.left
    have r : p=site 0 0 (j-2,j) := by
      apply Prod.ext <;> simp only [site,seedPoint,j,weight] at * <;> omega
    rw [r]
    exact g _ _ hj (row_live hj)
  exact ⟨fun e => (inband (h.clean old finish p on e)).elim,
    fun e => (inband (c.band p e)).elim⟩

#print axioms Chart.live
#print axioms Track.clean
#print axioms Chart.visible
end LangtonsAnt.Pigment.Seal
