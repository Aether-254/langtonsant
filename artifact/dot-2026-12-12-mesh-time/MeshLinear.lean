import MeshPower

/-!
# Gap at most two: a linear bound, independently of support
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth (tally tally_step)
open Time (tally_rotation)

noncomputable section
open scoped Classical

variable {D : Int → Prop}

/-- Every two moves use each coordinate axis exactly once. -/
private theorem step_pair (s : State) :
    (step (step s)).pos.1=s.pos.1+1 ∨ (step (step s)).pos.1=s.pos.1-1 := by
  have he : (step (step s)).pos =
      move (move s.pos (turn (s.board s.pos) s.dir))
        (turn (readColor s 1) (turn (s.board s.pos) s.dir)) := rfl
  rw [he]
  cases s.dir <;> cases s.board s.pos <;> cases readColor s 1 <;> first | left; rfl | right; rfl

private theorem pair (h : Spaced D 2) (s : State) :
    D s.pos.1 ∨ D (step (step s)).pos.1 := by
  have aux {x y : Int} (he : y=x+1) : D x ∨ D y := by
    obtain ⟨v,hl,hu,hd⟩ := h x
    have : v=x ∨ v=y := by omega
    rcases this with hv|hv
    · exact Or.inl (hv ▸ hd)
    · exact Or.inr (hv ▸ hd)
  rcases step_pair s with h|h
  · exact aux h
  · exact (aux (x:=(step (step s)).pos.1) (y:=s.pos.1) (by omega)).symm

theorem every_other (h : Spaced D 2) (s : State) (n : Nat) :
    n≤2*visits Prod.fst D s n+2 := by
  unfold visits
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hl : n≤2
    · omega
    have h₀ := pair h s
    by_cases he : n=3
    · subst n
      rw [tally_step,tally_step,tally_step]
      rcases h₀ with h₀|h₀ <;> simp only [h₀,↓reduceIte] <;> omega
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    have h₁ := pair h (step s)
    have hh := ih k (by omega) (step (step (step (step s))))
    rw [tally_step,tally_step,tally_step,tally_step]
    rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;>
      simp only [h₀,h₁,↓reduceIte] <;> omega

theorem linear (h : Spaced D 2) (s : State) (n : Nat) :
    n≤2*visits Prod.fst D s n+2 ∧ n≤2*visits Prod.snd D s n+2 := by
  refine ⟨every_other h s n,?_⟩
  have hh := every_other h (rotateState .east s) n
  unfold visits at hh
  rw [tally_rotation] at hh
  exact hh

/-- The additive two cannot be lowered: the blank ant has two initial
queries on the same row before its first vertical move. -/
theorem endpoint :
    Spaced (fun y => y%2=1) 2 ∧ visits Prod.snd (fun y => y%2=1) blank 2=0 := by
  refine ⟨Spaced.residue (g:=2) (by omega) 1,Time.empty ?_⟩
  intro i hi
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl <;> decide

end
end LangtonsAnt.Picket.Mesh
