import FoldGraph

/-!
# Every prospective phase on a circuit survives forever

A successful traverse gives permanent survival even though its
local live check ran only for B steps. This will certify that every
chosen delay really was the physical last arrival.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Survives (B : Nat) (l : List Int) := ∀ i, 0≤(run (seed B l) i).pos.1

variable {v : Point} {B n P q i : Nat} {d : Int} {l r : List Int}

theorem Patch.after (h : Patch B n l r d q) (hr : Survives B r)
    (hi : q≤i) : (n:Int)≤(run (seed B l) i).pos.1 := by
  have hh := congrArg Prod.fst (mirror_prefix (n:=i-q) h.copy (fun j _ => hr j)).1
  simp only [addPoint] at hh
  rw [←run_add,show q+(i-q)=i by omega] at hh
  have := hr (i-q)
  omega

theorem Patch.survives (h : Patch B n l l d q) : Survives B l :=
  fun i => (h.tile.lift h.duration (Int.natCast_nonneg n) i).1

theorem Prospects.survives (h : Prospects B n l r d q) (hr : Survives B r) :
    Survives B l := by
  by_cases hn : n=0
  · subst n
    cases h
    exact hr
  have hh := h.patch (by omega)
  intro i
  by_cases hi : i<q
  · exact hh.inside i hi
  exact Int.le_trans (Int.natCast_nonneg n) (hh.after hr (by omega))

theorem circuit_survives (h : circuit B l n=some (v,P)) (hi : i≤n) :
    live B (climb B l i)=true ∧ Survives B (climb B l i) := by
  obtain ⟨hn,hv,ha,rfl,rfl⟩ := circuit_iff.mp h
  have hh : ∀ j, j≤n → live B (climb B l j)=true := by
    intro j hj
    by_cases he : j=n
    · rw [he,ha]
      exact hv 0 hn
    exact hv j (by omega)
  have hp := live_chain hh
  rw [ha] at hp
  have hg : ∀ j, j≤n-i → live B (climb B (climb B l i) j)=true := by
    intro j hj
    rw [←climb_add]
    exact hh (i+j) (by omega)
  have hu := live_chain hg
  rw [←climb_add,show i+(n-i)=n by omega,ha] at hu
  exact ⟨hh i hi,hu.survives (hp.patch hn).survives⟩

#print axioms Patch.after
#print axioms Prospects.survives
#print axioms circuit_survives

end LangtonsAnt.FreshPieces.Fold
