import JunctionMass
import PocketBudget

/-!
# Finite extents: per-row and per-arm costs

Both coordinate spans are strictly below D. The arm may lie far
from the window, so its lower cut is raised to the minimum observed
coordinate when needed. No cost is incurred in the unused gap.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth (tally upper)
open Mouth.Pocket (enclosed charge row on_queries)
open Mouth.Local (depth)
open Mouth.Pocket.Ten.Track (seen_mem)
noncomputable section

def Spans (s : State) (n D : Nat) : Prop :=
  ∀ i, i≤n → ∀ j, j≤n → (run s i).pos.1 < (run s j).pos.1+D ∧
    (run s i).pos.2 < (run s j).pos.2+D

def rowPrice (W D E : Nat) := (33*E+83*D+13)*(4*D+1)^depth W

variable {s : State} {W n D : Nat} {X Y : Int} {p : Point}

theorem Spans.rotate (h : Spans s n D) (d : Direction) :
    Spans (rotateState d s) n D := by
  intro i hi j hj
  have h₁ := h i hi j hj
  have h₂ := h j hj i hi
  rw [rotate_run,rotate_run]
  cases d <;> simp only [rotateState,rotatePoint] <;> omega

theorem lowest (s : State) (n : Nat) :
    ∃ i≤n, ∀ j, j≤n → (run s i).pos.2 ≤ (run s j).pos.2 := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro j hj;rw [show j=0 by omega];omega
  | succ n ih =>
    obtain ⟨i,hi,hh⟩ := ih
    by_cases ht : (run s i).pos.2 ≤ (run s (n+1)).pos.2
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases h : j≤n
      · exact hh _ h
      rwa [show j=n+1 by omega]
    · refine ⟨n+1,by omega,?_⟩
      intro j hj
      by_cases h : j≤n
      · have := hh j h;omega
      rw [show j=n+1 by omega];omega

def armMass (X Y : Int) (W : Nat) (d : Direction) (s : State) (n : Nat) :=
  upper (cut X Y W d) (rotateState d s) n

theorem armCost (X Y : Int) (W : Nat) (d : Direction) (h : Spans s n D) :
    armMass X Y W d s n ≤ rowPrice W D (leaks X Y W s n)*(4*D+1) := by
  obtain ⟨i,hi,hh⟩ := lowest (rotateState d s) n
  let B := max (cut X Y W d) (run (rotateState d s) i).pos.2
  have he (j : Nat) (hj : j≤n)
      (hz : cut X Y W d ≤ (run (rotateState d s) j).pos.2) :
      B ≤ (run (rotateState d s) j).pos.2 ∧ (run (rotateState d s) j).pos.2 < B+D := by
    have := hh j hj
    have := (h.rotate d j hj i hi).2
    unfold B;omega
  have hu := enclosed (Int.le_max_left _ _) he (spill X Y W d s n)
  rw [charge,Nat.pow_succ,←Nat.mul_assoc] at hu
  exact hu

theorem sideCost (hp : ¬hub X Y W p) (h : Spans s n D) :
    visits s n p ≤ 4*rowPrice W D (leaks X Y W s n) := by
  by_cases hv : 0<visits s n p
  · obtain ⟨d,hd⟩ := side hp
    rw [←rotate_visits s n d] at hv ⊢
    obtain ⟨i,hi,he⟩ := seen_mem.mp (mem_sites hv)
    change (run (rotateState d s) i).pos = rotatePoint d p at he
    have hk : Mouth.spill (base X Y W d) (rotatePoint d p).2 W D (rotateState d s) n ≤
        leaks X Y W s n := by
      apply Nat.le_trans _ (spill X Y W d s n)
      apply on_queries
      intro j hj hp'
      have hh := (h.rotate d j (by omega) i (by omega)).2
      rw [he] at hh
      unfold Mouth.miss at hp'
      change _ ∧ Mouth.Local.beyond _ _ _
      unfold Mouth.Local.beyond;omega
    exact Nat.le_trans (visit_row _ _ _) (row hk (Int.le_refl _))
  · exact Nat.le_trans (Nat.le_of_not_gt hv) (Nat.zero_le _)

theorem siteCost (X Y : Int) (W : Nat) (h : Spans s n D) (p : Point) :
    visits s n p+8 ≤ 2*((4*rowPrice W D (leaks X Y W s n)+4)*3^W) :=
  global (X:=X) (Y:=Y) (fun _ hp => sideCost hp h) p

end
end LangtonsAnt.RangePower.Junction
