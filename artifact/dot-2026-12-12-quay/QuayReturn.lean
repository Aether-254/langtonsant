import QuayOne

/-!
# First altered read is far; the stationary reserve is used later

Both spatial and temporal separation can be made arbitrarily large.
The candidate trajectory must actually return from the distant mark
to each of the fixed reserve sites if the reserve is nonempty.
-/
namespace LangtonsAnt.Pigment.Quay
open Palette Strata Ledger
set_option maxHeartbeats 820000
variable {f g : FiniteState} {ps : List Point} {w n r : Nat}

theorem retreat (s : State) (k : Nat) :
    norm s.pos≤norm (run s k).pos+k := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [run_succ]
    let d := (step (run s i)).dir
    change norm s.pos≤norm (move (run s i).pos d)+_
    have w (p : Point) (u : Direction) : norm p≤norm (move p u)+1 := by
      cases u <;> simp only [move,norm] <;> omega
    have z := w (run s i).pos d
    omega

theorem fork (m : Match f g n) (b : trace g≠trace f) :
    ∃ j≥n, Match f g j ∧ readColor g.toState j≠readColor f.toState j ∧
      ((run f.toState j).pos∈g.black ↔ (run f.toState j).pos∉f.black) := by
  have u : ∃ t, readColor g.toState t≠readColor f.toState t := by
    apply Classical.byContradiction
    intro h
    exact b (funext fun i => Classical.byContradiction fun e => h ⟨i,e⟩)
  obtain ⟨j,d,h⟩ := exists_first_nat _ u
  have e : Match f g j := ⟨m.pos,m.dir,fun i l => Classical.byContradiction (h i l)⟩
  have a : ¬ ((run f.toState j).pos∈g.black ↔ (run f.toState j).pos∈f.black) := by
    intro y
    apply d
    have v : Fuse.Same g.toState f.toState (j+1) := by
      apply (Fuse.cylinder (s:=g.toState) (t:=f.toState) m.pos m.dir).mpr
      intro i l
      by_cases w : i=j
      · rw [w];exact decide_eq_decide.mpr y
      exact decide_eq_decide.mpr (sees e i (by omega))
    exact v j (Nat.lt_succ_self _)
  refine ⟨j,Nat.le_of_not_lt (fun l => d (m.reads j l)),e,d,?_⟩
  constructor
  · exact fun p q => a ⟨fun _ => q,fun _ => p⟩
  exact fun q => Classical.byContradiction fun p =>
    a ⟨fun h => (p h).elim,fun h => (q h).elim⟩

theorem Split.first (a : Split f w ps) (m : Match f g n)
    (b : Good (Minimal (f.black.length+w)) (trace g))
    (u : Dock.Extension (stock f ps) g n r (w-ps.length)) :
    ∃ j≥n, Match f g j ∧ readColor g.toState j≠readColor f.toState j ∧
      r<norm (run f.toState j).pos ∧
      (run f.toState j).pos∈g.black ∧ (run f.toState j).pos∉f.black ∧
      ∀ i<j, (run f.toState i).pos≠(run f.toState j).pos := by
  have t := a.short
  have no : trace g≠trace f := by
    intro e
    exact b.1.2 f.black.length (by omega) ⟨f,Nat.le_refl _,e.symm⟩
  obtain ⟨j,l,p,d,q⟩ := fork m no
  obtain ⟨ys,e,_,_,far⟩ := u.cells
  have out : (run f.toState j).pos∉f.black := by
    intro h
    apply q.mp _ h
    rw [e]
    exact List.mem_append_left _ (List.mem_append_left _ h)
  have in_new := q.mpr out
  have y : (run f.toState j).pos∈ys := by
    have z := in_new
    rw [e,stock,List.mem_append,List.mem_append] at z
    rcases z with (x|v)|b
    · exact (out x).elim
    · exact (a.stationary _ v j rfl).elim
    exact b
  refine ⟨j,l,p,d,(far _ y).2.1,in_new,out,?_⟩
  intro i k v
  have z := sees p i k
  rw [v] at z
  exact out (z.mp in_new)

theorem Split.returning (a : Split f w ps) (N R L : Nat) :
    ∃ g, Dock.Extension (stock f ps) g N R (w-ps.length) ∧
      Good (Minimal (f.black.length+w)) (trace g) ∧
      ∃ j≥N, Match f g j ∧ readColor g.toState j≠readColor f.toState j ∧
        R<norm (run g.toState j).pos ∧
        ∀ p∈ps, (∃ k, (run g.toState k).pos=p) ∧
          ∀ k, (run g.toState k).pos=p → j+L<k := by
  let B := radius (stock f ps)
  obtain ⟨g,e,m,_,b,h⟩ := a.extend N (R+B+L)
  obtain ⟨j,l,u,d,x,_⟩ := a.first m b e
  rw [←(u.pose (Nat.le_refl j)).1] at x
  have small : Dock.Extension (stock f ps) g N R (w-ps.length) := by
    obtain ⟨qs,v,y,z,t⟩ := e.cells
    refine ⟨⟨qs,v,y,z,fun p o => ?_⟩,e.cost,e.unique,e.same,e.road⟩
    obtain ⟨q,i,r⟩ := t p o
    exact ⟨q,by omega,r⟩
  refine ⟨g,small,b,j,l,u,d,by omega,?_⟩
  intro p v
  obtain ⟨k,_,y⟩ := h p v
  refine ⟨⟨k,y⟩,?_⟩
  intro i z
  have earlier : j<i := by
    apply Nat.lt_of_not_ge
    intro r
    exact a.stationary _ v i ((u.pose r).1.symm.trans z)
  have near : norm p≤B := norm_le (s:=stock f ps)
    (List.mem_cons_of_mem _ (List.mem_append_right _ v))
  have t := retreat (run g.toState j) (i-j)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt earlier),z] at t
  omega

#print axioms fork
#print axioms Split.first
#print axioms Split.returning
end LangtonsAnt.Pigment.Quay
