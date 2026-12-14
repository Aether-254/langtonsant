import ClipCover

/-!
# Aperiodic complete walls with gaps at most eleven

The set of wall coordinates itself can be selected adaptively at the
end of the prefix. A corollary covers every modulus from one to eleven.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (rangeSize)
open Bent (exterior)

noncomputable section

def Spaced (D : Int → Prop) (g : Nat) : Prop :=
  ∀ B : Int, ∃ y, B≤y ∧ y<B+g ∧ D y

variable {g g' : Nat} {D : Int → Prop} {s : State} {r d : Nat}

theorem Spaced.mono (h : Spaced D g) (hg : g≤g') : Spaced D g' := by
  intro B
  obtain ⟨y,hl,hu,hy⟩ := h B
  exact ⟨y,hl,by omega,hy⟩

theorem Spaced.neg (h : Spaced D g) : Spaced (fun x => D (-x)) g := by
  intro B
  obtain ⟨y,hl,hu,hy⟩ := h (-B-g+1)
  exact ⟨-y,by omega,by omega,by simpa only [Int.neg_neg] using hy⟩

theorem Spaced.residue (hg : 0<g) (j : Int) : Spaced (fun y => y%g=j%g) g := by
  intro B
  have h₀ := Int.emod_nonneg (j-B) (by omega : (g:Int)≠0)
  have h₁ := Int.emod_lt_of_pos (j-B) (by omega : (0:Int)<g)
  refine ⟨B+(j-B)%g,by omega,by omega,?_⟩
  dsimp only
  rw [Int.add_emod_emod,show B+(j-B)=j by omega]

private theorem missing (h : Spaced D 11) : Broken (fun p => ¬D p.2) := by
  intro _ _ B _ _
  obtain ⟨y,hl,hu,hy⟩ := h B
  refine ⟨y,hl,by omega,?_⟩
  intro q _ _ he hn
  exact hn (he.symm ▸ hy)

theorem rows (h : Spaced D 11) : Admissible (fun p => ¬D p.2) :=
  ⟨.north,missing h⟩

theorem columns (h : Spaced D 11) : Admissible (fun p => ¬D p.1) :=
  ⟨.east,missing h.neg⟩

/-- The old fixed ten-row aperture cannot describe even the complement
of the even rows: its two excluded endpoints differ by eleven. -/
theorem strict :
    Admissible (fun p => p.2%2≠0) ∧ ¬ Picket.Admissible (fun p => p.2%2≠0) := by
  constructor
  · apply rows (D:=fun y => y%2=0)
    exact (Spaced.residue (g:=2) (by omega) 0).mono (by omega)
  rintro ⟨a,h⟩
  have hp : Bent.turnRegion a (fun p => p.2%2≠0) (1,1) := by
    cases a <;> simp only [Bent.turnRegion,rotatePoint,inverseRotation] <;> omega
  obtain ⟨B,_,hf⟩ := h (1,1) hp
  have h₀ := hf (1,B-1) (by dsimp only;omega) (by dsimp only;omega) (Or.inl rfl)
  have h₁ := hf (1,B+10) (by dsimp only;omega) (by dsimp only;omega) (Or.inr rfl)
  cases a <;> simp only [Bent.turnRegion,rotatePoint,inverseRotation] at h₀ h₁ <;> omega

def sites (f : Point → Int) (D : Int → Prop) (s : State) (n : Nat) :=
  (exterior (fun p => ¬D (f p)) s n).length

theorem site_bound (s : State) (n : Nat) (h : Spaced D 11) :
    rangeSize s n ≤ 861*sites Prod.fst D s n+817*((ink s n).length+1) ∧
    rangeSize s n ≤ 861*sites Prod.snd D s n+817*((ink s n).length+1) :=
  ⟨local_bound s n (columns h),local_bound s n (rows h)⟩

/-- The same threshold works for all arrays with gaps ≤ 11, even
without periodicity, and on both axes counted separately. -/
theorem uniform (hf : FiniteSupport s.board) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ D, Spaced D 11 →
      r*rangeSize s n ≤ d*sites Prod.fst D s n ∧
      r*rangeSize s n ≤ d*sites Prod.snd D s n := by
  obtain ⟨N,hN⟩ := support_density hf hr
  exact ⟨N,fun n hn _ h => ⟨hN n hn _ (columns h),hN n hn _ (rows h)⟩⟩

theorem moduli (hf : FiniteSupport s.board) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ m : Nat, 0<m → m≤11 → ∀ j : Int,
      r*rangeSize s n ≤ d*sites Prod.fst (fun x => x%m=j%m) s n ∧
      r*rangeSize s n ≤ d*sites Prod.snd (fun y => y%m=j%m) s n := by
  obtain ⟨N,hN⟩ := uniform hf hr
  exact ⟨N,fun n hn _ hm hm' j => hN n hn _ ((Spaced.residue hm j).mono hm')⟩

end
end LangtonsAnt.Picket.Mesh
