import SignSignatureRays

/-!
# Exact contact cutoff

The prefix sweep includes index 0 and excludes U. The ray part
includes U and everything later. Neither part is dispensable.
-/

namespace LangtonsAnt.SignTrace.Signature
open Onset (Clocks)

def cutoff (f : FiniteState) (U P : Nat) (w : Point) : Nat :=
  max (early f U) (late f U P w)

variable {f : FiniteState} {U P u a L p j : Nat} {w v : Point}

theorem cutoff_le (h : HighwayFrom f.toState U P w) (hp : 0<P) (B : Nat) :
    cutoff f U P w≤B ↔ ∀ j, (f.run j).pos∈f.black → j<B := by
  rw [cutoff,Nat.max_le,early_le,late_le h hp]
  constructor
  · rintro ⟨he,hl⟩ j
    by_cases hi : j<U
    · exact he j hi
    exact hl j (by omega)
  intro hh
  exact ⟨fun i _ => hh i,fun i _ => hh i⟩

theorem missed (h : HighwayFrom f.toState U P w) (hp : 0<P) :
    cutoff f U P w=0 ↔ ∀ j, (f.run j).pos∉f.black := by
  rw [←Nat.le_zero,cutoff_le h hp]
  simp

theorem before (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (ha : ∀ j, U≤j → (f.run j).pos∉f.black) :
    cutoff f U P w=early f U := by
  have hz := (late_le h hp 0).mpr (fun j hj hb => (ha j hj hb).elim)
  unfold cutoff
  omega

theorem exact_last (h : HighwayFrom f.toState U P w) (hp : 0<P) :
    cutoff f U P w=j+1 ↔
      (f.run j).pos∈f.black ∧ ∀ k, j<k → (f.run k).pos∉f.black := by
  have hh := cutoff_le h hp j
  have hs := cutoff_le h hp (j+1)
  constructor
  · intro he
    have he' := hs.mp (by omega)
    constructor
    · apply Classical.byContradiction
      intro hm
      have hj := hh.mpr fun k hk => by
        have hl := he' k hk
        have hn : k≠j := by rintro rfl;contradiction
        omega
      omega
    intro k hk hm
    have := he' k hm
    omega
  rintro ⟨hm,he⟩
  have hl := (cutoff_le h hp _).mp (Nat.le_refl _) j hm
  have hu := hs.mpr fun k hk => Nat.lt_of_not_le (fun he' => he k (by omega) hk)
  omega

theorem cutoff_eq (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (hc : Clocks f.toState f.toState.board u a L p v) : cutoff f U P w=L := by
  have hm (i : Nat) : f.toState.board (run f.toState i).pos=true ↔
      (f.run i).pos∈f.black := by
    rw [AffineCheck.position]
    simp [FiniteState.toState]
  apply Nat.le_antisymm
  · apply (cutoff_le h hp _).mpr
    intro i hi
    exact Nat.lt_of_not_le fun he => by
      have := (hm i).mpr hi
      rw [Onset.contact hc he] at this
      contradiction
  cases L with
  | zero => exact Nat.zero_le _
  | succ i =>
    exact (cutoff_le h hp _).mp (Nat.le_refl _) i ((hm _).mp (Onset.last hc))

end LangtonsAnt.SignTrace.Signature
