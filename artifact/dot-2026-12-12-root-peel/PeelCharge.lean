import PhaseMass

/-!
# Opposite diagonal extremities share one exterior budget

Wrong-color corner visits charge a north/east neighbor, or after a
half-turn a south/west neighbor. The two charged half-planes are
disjoint, even if all the selected sites have the same diagonal weight.
-/

namespace LangtonsAnt.RangePower.Root.Peel
open DiagonalStrip (upperColor visits_le_twice_color_add_one bad_visits_charge)
open Mouth (tally tally_step tally_end tally_mono tally_le visits_eq)
open Phase (outside)
open Picket.Time (tally_rotation)
noncomputable section
open scoped Classical

theorem disjoint {f g h : Point → Prop}
    (hf : ∀ p, f p → h p) (hg : ∀ p, g p → h p) (hd : ∀ p, f p → ¬g p)
    (s : State) (n : Nat) : tally f s n + tally g s n ≤ tally h s n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [tally_step,tally_step,tally_step]
    by_cases he : f s.pos
    · rw [ite_eq_left he,ite_eq_right (hd _ he),ite_eq_left (hf _ he)]
      omega
    by_cases hu : g s.pos
    · rw [ite_eq_right he,ite_eq_left hu,ite_eq_left (hg _ hu)]
      omega
    rw [ite_eq_right he,ite_eq_right hu]
    split <;> omega

theorem upper (s : State) (p : Point) (n : Nat) :
    visits s n p ≤ 2*tally (fun q => weight p < weight q) s (n+1)+3 := by
  have hv := visits_le_twice_color_add_one s p (!upperColor s p) n
  have hh := bad_visits_charge s p n
  have hu := disjoint (f:=fun q => q=move p .north) (g:=fun q => q=move p .east)
    (h:=fun q => weight p < weight q)
    (by intro q h;subst q;simp [weight,move];omega)
    (by intro q h;subst q;simp [weight,move];omega)
    (by intro q h;subst q;simp [move,Prod.ext_iff];omega) s (n+1)
  rw [visits_eq,visits_eq] at hh
  unfold visits
  omega

theorem lower (s : State) (p : Point) (n : Nat) :
    visits s n p ≤ 2*tally (fun q => weight q < weight p) s (n+1)+3 := by
  have hu := upper (rotateState .south s) (rotatePoint .south p) n
  unfold visits at hu ⊢
  rw [visits_eq,tally_rotation,tally_rotation] at hu
  rw [visits_eq]
  have hp : (fun q => rotatePoint .south q=rotatePoint .south p)=(fun q => q=p) := by
    funext q
    simp [rotatePoint,Prod.ext_iff]
  have hw : (fun q => weight (rotatePoint .south p)<weight (rotatePoint .south q)) =
      (fun q => weight q < weight p) := by
    funext q
    apply propext
    simp only [weight,rotatePoint]
    omega
  rwa [hp,hw] at hu

theorem opposite {xs : List Point} {p q : Point}
    (h : ∀ z ∈ xs, weight q ≤ weight z ∧ weight z ≤ weight p)
    (hw : weight q ≤ weight p) (s : State) (n : Nat) :
    visits s n p + visits s n q ≤ 2*outside xs s n+8 := by
  have hh := disjoint (f:=fun z => weight p < weight z) (g:=fun z => weight z < weight q)
      (h:=fun z => z ∉ xs)
      (fun z he hz => by have := h z hz;omega)
      (fun z he hz => by have := h z hz;omega)
      (fun z he hg => by omega) s (n+1)
  have hu := upper s p n
  have hd := lower s q n
  rw [tally_end (fun z => z ∉ xs)] at hh
  unfold outside
  split at hh <;> omega

end
end LangtonsAnt.RangePower.Root.Peel
