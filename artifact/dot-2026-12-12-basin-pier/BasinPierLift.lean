import BasinInletReport

/-!
# Visits to a fresh interior junction

We use signed coordinates for the geometry, not to reflect the ant.
For the junction (x,y+1) put the two lower-rank neighbors at (x,y)
and (x−1,y+1). The color-specific hit records carry actual times.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

def Touch (s : State) (q : Bool) (x y : Int) (i : Nat) : Prop :=
  (run s i).pos=(x,sign q y)

structure Hit (s : State) (q : Bool) (x y : Int) (i : Nat) (b : Bool) : Prop where
  here : Touch s q x (y+1) i
  color : readColor s i=b

variable {s : State} {q b : Bool} {x y : Int} {i j : Nat}

theorem Touch.pos (e : Touch s q x y i) (hs : s.pos.1<x) : 0<i := by
  apply Nat.pos_of_ne_zero
  intro h
  subst i
  change s.pos=(x,sign q y) at e
  rw [e] at hs
  exact Int.lt_irrefl _ hs

theorem Hit.fresh (h : Hit s q x y i b) (hc : Clear s x) :
    ∃ j, j≤i ∧ Hit s q x y j false := by
  obtain ⟨j,hj,hp,hm⟩ := Spray.first_time (Touch s q x (y+1)) h.here
  have hf : Ripple.Fibre.Fresh s j := fun k hk he => hm k hk (he.trans hp)
  refine ⟨j,hj,hp,?_⟩
  rw [Oblique.Clock.Ink.First.ink hf]
  have hp' := congrArg Prod.fst (show (run s j).pos=(x,sign q (y+1)) from hp)
  exact hc _ (by dsimp at hp';omega)

theorem Hit.between (hi : Hit s q x y i b) (hj : Hit s q x y j b) (hlt : i<j) :
    ∃ k, i<k ∧ k<j ∧ Hit s q x y k (!b) := by
  apply Classical.byContradiction
  intro hn
  let p : Point := (x,sign q (y+1))
  have prior (n : Nat) (he : i≤n) (hl : n<j) (hp : (run s n).pos=p) :
      readColor s n=b := by
    by_cases hu : i=n
    · rw [←hu];exact hi.color
    have hz : readColor s n≠(!b) := fun hh => hn ⟨n,by omega,hl,hp,hh⟩
    cases b <;> cases e : readColor s n <;> simp [e] at hz ⊢
  have state (n : Nat) (hh : i<n) (hu : n≤j) : (run s n).board p=(!b) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : (run s n).pos=p
      · rw [←prior n (by omega) (by omega) e]
        change LangtonsAnt.flip (run s n).board (run s n).pos p=(!((run s n).board (run s n).pos))
        simp [LangtonsAnt.flip,e]
      have hne : n≠i := by intro h;subst n;exact e hi.here
      rw [run_succ,step]
      exact (flip_other _ (Ne.symm e)).trans (ih (by omega) (by omega))
  have hh := hj.color
  rw [readColor,show (run s j).pos=p from hj.here,state j hlt (Nat.le_refl _)] at hh
  cases b <;> contradiction

theorem Hit.diff (hi : Hit s q x y i false) (hj : Hit s q x y j true) : i≠j := by
  intro h
  subst i
  have := hi.color.symm.trans hj.color
  contradiction

end LangtonsAnt.Basin.Pier
