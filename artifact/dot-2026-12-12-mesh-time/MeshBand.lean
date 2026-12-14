import ClipGaps
import TimeRing

/-!
# Propagation from any set of full columns

Distance-m halos do not assume periodic spacing. The neighbor current
estimate uses the whole preceding halo mass only as an upper bound.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth (tally times tally_mono)
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open Time (Covers bound_points west east)

noncomputable section
open scoped Classical

def visits (f : Point → Int) (D : Int → Prop) := tally (fun p => D (f p))

def Halo (D : Int → Prop) (m : Nat) (x : Int) : Prop :=
  ∃ y, x-m≤y ∧ y≤x+m ∧ D y

variable {D : Int → Prop} {s : State} {n m : Nat} {xs : List Point}

theorem sites_le (f : Point → Int) (D : Int → Prop) (s : State) (n : Nat) :
    sites f D s n≤visits f D s n := by
  let F := fun p => D (f p)
  have hd : (Bent.exterior (fun p => ¬D (f p)) s n).Nodup :=
    (seen_nodup _ _).sublist List.filter_sublist
  have hs : Bent.exterior (fun p => ¬D (f p)) s n ⊆ (times F s n).map (trace s) := by
    intro p hp
    obtain ⟨hv,he⟩ := List.mem_filter.mp hp
    have h' := @of_decide_eq_true _ (@instDecidableNot (¬D (f p)) (Classical.propDecidable _)) he
    have hf : F p := Classical.byContradiction h'
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hv
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
      @decide_eq_true _ (Classical.propDecidable _) hf⟩,rfl⟩
  have hh := hd.length_le_of_subset hs
  rw [List.length_map] at hh
  exact hh

theorem halo_zero (D : Int → Prop) : Halo D 0=D := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,hl,hu,hy⟩
    exact (show y=x by omega) ▸ hy
  · exact fun h => ⟨x,by omega,by omega,h⟩

theorem halo_step {x : Int} (h : Halo D (m+1) x) :
    Halo D m x ∨ Halo D m (x-1) ∨ Halo D m (x+1) := by
  obtain ⟨y,hl,hu,hy⟩ := h
  by_cases h₁ : y<x-m
  · exact Or.inr (Or.inl ⟨y,by omega,by omega,hy⟩)
  by_cases h₂ : x+m<y
  · exact Or.inr (Or.inr ⟨y,by omega,by omega,hy⟩)
  exact Or.inl ⟨y,by omega,by omega,hy⟩

theorem Spaced.halo (h : Spaced D (5+2*m)) : Spaced (Halo D m) 5 := by
  intro B
  obtain ⟨y,hl,hu,hy⟩ := h (B-m)
  by_cases h₁ : y<B
  · exact ⟨B,by omega,by omega,y,by omega,by omega,hy⟩
  by_cases h₂ : B+4<y
  · exact ⟨B+4,by omega,by omega,y,by omega,by omega,hy⟩
  exact ⟨y,by omega,by omega,y,by omega,by omega,hy⟩

theorem adjacent_visits (hc : Covers s n xs) (D : Int → Prop) (m : Nat) :
    visits Prod.fst (Halo D (m+1)) s n ≤
      xs.length*(4*visits Prod.fst (Halo D m) s n+14*xs.length+2) := by
  unfold visits
  apply bound_points hc
  rintro ⟨x,y⟩ h
  rcases halo_step h with h|h|h
  · have := tally_mono (f:=fun q => q=(x,y)) (g:=fun p => Halo D m p.1)
      (fun _ he => he ▸ h) s n
    omega
  · exact west hc (fun p hp => hp.symm ▸ h) y
  · exact east hc (fun p hp => hp.symm ▸ h) y

theorem propagate (hc : Covers s n xs) (D : Int → Prop) (m : Nat) :
    visits Prod.fst (Halo D m) s n + (4*xs.length+1) ≤
      (4*xs.length+1)^m*(visits Prod.fst D s n+(4*xs.length+1)) := by
  induction m with
  | zero => rw [halo_zero,Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ m ih =>
    have hh := adjacent_visits hc D m
    have hmul := Nat.mul_le_mul_left xs.length
      (show 4*visits Prod.fst (Halo D m) s n+14*xs.length+2≤
        4*(visits Prod.fst (Halo D m) s n+(4*xs.length+1)) by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ (4*xs.length+1),Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4 xs.length]
    rw [Nat.mul_left_comm xs.length 4] at hmul
    omega

end
end LangtonsAnt.Picket.Mesh
