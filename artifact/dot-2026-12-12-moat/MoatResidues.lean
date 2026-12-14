import MoatDensity

/-!
# Positive lower density of every residue on both coordinate axes
-/

namespace LangtonsAnt.Picket
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen)
open Bent (exterior turnRegion)
open AxialTen.Local (Inside)

def hits (f : Point → Int) (j : Int) (s : State) (n : Nat) : Nat :=
  ((seen (trace s) n).filter fun p => decide (f p%11=j%11)).length

theorem rows (j : Int) : Admissible (fun p => p.2%11≠j%11) := by
  refine ⟨.north,?_⟩
  change Lanes (fun p => p.2%11≠j%11)
  intro p hp
  refine ⟨p.2-(p.2-j)%11+1,by unfold Inside;omega,?_⟩
  intro q _ _ he
  omega

theorem columns (j : Int) : Admissible (fun p => p.1%11≠j%11) := by
  refine ⟨.east,?_⟩
  intro p hp
  change (-p.2)%11≠j%11 at hp
  refine ⟨p.2-(p.2+j)%11+1,by unfold Inside;omega,?_⟩
  intro q _ _ he
  change ¬((-q.2)%11≠j%11)
  omega

theorem hits_eq (f : Point → Int) (j : Int) (s : State) (n : Nat) :
    hits f j s n=(exterior (fun p => f p%11≠j%11) s n).length := by
  classical
  unfold hits exterior
  congr 1
  apply List.filter_congr
  intro p _
  have same : ∀ {P Q : Prop} (hp : Decidable P) (hq : Decidable Q), (P ↔ Q) →
      @decide P hp = @decide Q hq := by
    intro P Q hp hq he
    cases hp <;> cases hq <;> simp_all
  apply same
  exact ⟨fun h hn => hn h,fun h => Classical.byContradiction h⟩

theorem residue_bound (s : State) (n : Nat) (j : Int) :
    rangeSize s n ≤ 861*hits Prod.fst j s n+817*((ink s n).length+1) ∧
    rangeSize s n ≤ 861*hits Prod.snd j s n+817*((ink s n).length+1) := by
  rw [hits_eq,hits_eq]
  exact ⟨local_bound s n (columns j),local_bound s n (rows j)⟩

/-- A single threshold for all residues and both axes. These are
separate coordinate counts, not simultaneous residue pairs. -/
theorem residue_density {s : State} (hf : FiniteSupport s.board) {r d : Nat} (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ j : Int, r*rangeSize s n ≤ d*hits Prod.fst j s n ∧
      r*rangeSize s n ≤ d*hits Prod.snd j s n := by
  obtain ⟨N,hN⟩ := support_density hf hr
  refine ⟨N,?_⟩
  intro n hn j
  rw [hits_eq,hits_eq]
  exact ⟨hN n hn _ (columns j),hN n hn _ (rows j)⟩

theorem residue_divergence {s : State} (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ j : Int, K<hits Prod.fst j s n ∧ K<hits Prod.snd j s n := by
  obtain ⟨N,hN⟩ := divergence hf K
  refine ⟨N,?_⟩
  intro n hn j
  rw [hits_eq,hits_eq]
  exact ⟨hN n hn _ (columns j),hN n hn _ (rows j)⟩

end LangtonsAnt.Picket
