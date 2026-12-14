import MeshBand

/-!
# Four-column components between wall lines

A set of wall indices intersecting every five consecutive integers
has complementary components of length at most four. No periodicity
or bound on the number of components is needed.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth (tally tally_end)
open Mouth.Pocket.Ten (trace unit_step)
open Time (Covers witness)

noncomputable section

variable {D : Int → Prop} {s : State} {n : Nat} {xs : List Point}

private theorem nearest {x : Int} (h : Spaced D 5) (hx : ¬D x) :
    ∃ y, y<x ∧ D y ∧ ∀ z, y<z → z≤x → ¬D z := by
  have aux (k : Nat) : ∀ v, v<x → D v → x-v≤k →
      ∃ y, y<x ∧ D y ∧ ∀ z, y<z → z≤x → ¬D z := by
    induction k with
    | zero => intro v hv _ he;omega
    | succ k ih =>
      intro v hv hd hlim
      by_cases hn : ∃ z, v<z ∧ z≤x ∧ D z
      · obtain ⟨z,hz,hz',hzd⟩ := hn
        have : z≠x := fun he => hx (he ▸ hzd)
        exact ih z (by omega) hzd (by omega)
      · exact ⟨v,hv,hd,fun z h₀ h₁ h₂ => hn ⟨z,h₀,h₁,h₂⟩⟩
  obtain ⟨v,hl,hu,hd⟩ := h (x-4)
  have : v≠x := fun he => hx (he ▸ hd)
  exact aux 4 v (by omega) hd (by omega)

theorem four_columns (h : Spaced D 5) (hz : visits Prod.fst D s n=0) (hn : 0<n) :
    ∃ X : Int, ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 := by
  have hm : ∀ i, i<n → ¬D (trace s i).1 := fun i hi => witness hz i hi
  obtain ⟨y,hy,hd,hmax⟩ := nearest h (hm 0 hn)
  obtain ⟨z,hl,hu,hz⟩ := h (y+1)
  have hz' : (trace s 0).1<z := by
    by_cases hv : z≤(trace s 0).1
    · exact False.elim (hmax z (by omega) hv hz)
    · omega
  have inside : ∀ i, i<n → y<(trace s i).1 ∧ (trace s i).1<z := by
    intro i hi
    induction i with
    | zero => exact ⟨hy,hz'⟩
    | succ i ih =>
      have := ih (by omega)
      have hstep := unit_step s i
      unfold Mouth.Pocket.Ten.Track.UnitMove at hstep
      have hv := hm (i+1) hi
      have hv₀ : (trace s (i+1)).1≠y := fun he => hv (he.symm ▸ hd)
      have hv₁ : (trace s (i+1)).1≠z := fun he => hv (he.symm ▸ hz)
      omega
  refine ⟨y+1,?_⟩
  intro i hi
  change y+1≤(trace s i).1 ∧ (trace s i).1≤y+1+3
  have := inside i hi
  omega

theorem encounter (hc : Covers s n xs) (h : Spaced D 5) (hn : 30*xs.length+27≤n) :
    0<visits Prod.fst D s (30*xs.length+27) := by
  apply Nat.lt_of_not_ge
  intro hv
  have hz : visits Prod.fst D s (30*xs.length+27)=0 := by omega
  obtain ⟨X,hX⟩ := four_columns h hz (by omega)
  have := StripFour.initial_black_budget (cells:=xs) hX (fun i hi _ => hc i (by omega))
  omega

theorem tally_add (F : Point → Prop) (s : State) (k m : Nat) :
    tally F s (k+m) = tally F s k + tally F (run s k) m := by
  induction m with
  | zero =>
    have hz : tally F (run s k) 0=0 := rfl
    rw [hz,Nat.add_zero,Nat.add_zero]
  | succ m ih =>
    rw [←Nat.add_assoc,tally_end,tally_end F (run s k),ih,run_add,Nat.add_assoc]

theorem blocks (hc : Covers s n xs) (h : Spaced D 5) :
    n < (30*xs.length+27)*(visits Prod.fst D s n+1) := by
  let k := 30*xs.length+27
  have hk : 0<k := by unfold k;omega
  change n < k*_
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : k≤n
    · have hp := encounter hc h hn
      change 0<visits Prod.fst D s k at hp
      have hs : Covers (run s k) (n-k) xs := by
        intro i hi
        unfold trace
        rw [←run_add]
        exact hc _ (by omega)
      have ht := ih (n-k) (by omega) hs
      have hh := tally_add (fun p => D p.1) s k (n-k)
      rw [show k+(n-k)=n by omega] at hh
      change visits Prod.fst D s n=visits Prod.fst D s k+visits Prod.fst D (run s k) (n-k) at hh
      have hm := Nat.mul_le_mul_left k
        (show visits Prod.fst D (run s k) (n-k)+1+1 ≤ visits Prod.fst D s n+1 by omega)
      rw [Nat.mul_succ] at hm
      omega
    · exact Nat.lt_of_lt_of_le (by omega : n<k) (Nat.le_mul_of_pos_right _ (by omega))

end
end LangtonsAnt.Picket.Mesh
