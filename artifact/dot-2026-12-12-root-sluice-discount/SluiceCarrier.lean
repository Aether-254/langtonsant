import SluiceLexicon
import OrchidGrowth

/-!
# Balanced carriers for the deleted black-initial open keys

Any family of simple scripts with a black-read count
determined by the remaining prefix survives dropping the last bit without collisions. If each
script starts black and has length W+1≥2, these prefixes count
distinct open W-keys in the black-initial half.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Bridge
open Pigment.Ledger (tape)
open Pigment.Orchid (walk)
open Pigment.Prism (tree openBit)

variable {W : Nat} {c : List Bool → Nat} {x y : List Bool} {D : List (List Bool)}
  {p : Point} {d : Direction}

theorem restore (hx : x≠[]) (hy : y≠[]) (hc : x.count true=y.count true)
    (he : x.dropLast=y.dropLast) : x=y := by
  have ha := List.dropLast_concat_getLast hx
  have hb := List.dropLast_concat_getLast hy
  rw [←ha,←hb,List.count_append,List.count_append,he] at hc
  rw [←ha,←hb,he]
  cases hu : x.getLast hx <;> cases hv : y.getLast hy <;>
    simp [hu,hv] at hc ⊢

theorem carrier (hW : 0<W) (hl : x.length=W+1) (hb : shade x=true)
    (hs : (walk p d x).Nodup) : x.dropLast∈half W true := by
  have ht := Pigment.Orchid.legal hs
  have hp := (Pigment.Orchid.simple hs).1
  rw [hl] at ht hp
  obtain ⟨s,he⟩ := Pigment.Prism.tree_iff.mp ht
  rw [←he,Pigment.Prism.length] at hp
  have hf := Pigment.Orchid.all_new hp W (Nat.lt_succ_self W)
  refine half_iff.mpr ⟨fertile_iff.mpr ?_,?_⟩
  · rw [←he,Pigment.Gloss.tape_succ,List.dropLast_concat]
    exact ⟨Pigment.Prism.tree_iff.mpr ⟨s,rfl⟩,(Pigment.Prism.bit _ _).mpr hf⟩
  · cases x with
    | nil => contradiction
    | cons b xs =>
      have hn : xs≠[] := by intro h;rw [h] at hl;simp at hl;omega
      rw [List.dropLast_cons_of_ne_nil hn]
      exact hb

theorem cards (hW : 0<W) (hn : D.Nodup)
    (h : ∀ x∈D, x.length=W+1 ∧ shade x=true ∧ x.count true=c x.dropLast ∧
      ∃ p d, (walk p d x).Nodup) :
    D.length ≤ (half W true).length := by
  have hu : (D.map List.dropLast).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hn
    intro x y hx hy he hxy
    obtain ⟨_,ha,hb,_⟩ := h x hx
    obtain ⟨_,hd,hf,_⟩ := h y hy
    exact he (restore (by intro hh;subst x;contradiction)
      (by intro hh;subst y;contradiction) (hb.trans ((congrArg c hxy).trans hf.symm)) hxy)
  have hh : D.map List.dropLast ⊆ half W true := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl,hb,_,p,d,hs⟩ := h x hx
    exact carrier hW hl hb hs
  simpa only [List.length_map] using hu.length_le_of_subset hh

end LangtonsAnt.BlackCountBound.Sluice.Bridge
