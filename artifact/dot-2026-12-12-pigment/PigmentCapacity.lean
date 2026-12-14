import PigmentStripe

/-!
# The radius of the black set alone eventually exceeds every bound

A head too far beyond both the old state and the new black set would
have crossed an empty stripe, contradicting the stripe residue.
-/
namespace LangtonsAnt.Pigment
open Palette BoardTrace
set_option maxHeartbeats 0

variable {s t : FiniteState} {n R : Nat} {xs : List Point}
def proxy (xs : List Point) : FiniteState := ⟨xs,(0,0),.north⟩
def extent (xs : List Point) : Nat := radius (proxy xs)

theorem within {p : Point} (h : p∈xs) : norm p≤extent xs :=
  norm_le (s:=proxy xs) (List.mem_cons_of_mem _ h)

theorem extent_le (s : FiniteState) : extent s.black≤radius s := by
  apply radius_le
  intro p hp
  rcases List.mem_cons.mp hp with eq|e
  · rw [eq];simp [proxy,norm]
  exact norm_le (List.mem_cons_of_mem _ e)

theorem extent_rotate (r : Direction) (s : FiniteState) :
    extent (s.rotate r).black=extent s.black := by
  have e : (s.rotate r).black=((proxy s.black).rotate r).black := rfl
  have h : radius (proxy ((proxy s.black).rotate r).black)=
      radius ((proxy s.black).rotate r) := by
    have h' : proxy ((proxy s.black).rotate r).black=
        {((proxy s.black).rotate r) with dir:=.north} := by
      simp [proxy,FiniteState.rotate,rotatePoint_zero]
    rw [h']
    rfl
  rw [e]
  exact h.trans (radius_rotate r _)

private theorem within_axis (b : Bool) (p : Point) :
    (coord b p).natAbs≤norm p := by
  cases b <;> simp [coord,norm] <;> omega

private theorem no_skip (rel : run s.toState n=t.toState)
    (b : Bool) (old : radius s≤R) (now : extent t.black≤R) :
    (coord b t.pos).natAbs≤R+1 := by
  have before : (coord b s.toState.pos).natAbs≤R := by
    exact Nat.le_trans (within_axis b s.pos)
      (Nat.le_trans (norm_le (s:=s) (p:=s.pos) (by simp [points])) old)
  have avoid (X : Int) (away : R<X.natAbs)
      (between : Between X (coord b s.toState.pos) (coord b t.pos)) : False := by
    have e : Between X (coord b s.toState.pos) (coord b (run s.toState n).pos) := by
      rw [rel];exact between
    have fresh : ∀ p, coord b p=X → s.toState.board p=false := by
      intro p eq
      have f : p∉s.black := by
        intro a
        have z := Nat.le_trans (within_axis b p)
          (Nat.le_trans (norm_le (s:=s) (List.mem_cons_of_mem _ a)) old)
        omega
      simp [FiniteState.toState,f]
    obtain ⟨p,_,_,ep,_,hp,_⟩ := crossed_white_pair b X s.toState n e fresh
    rw [rel] at hp
    have a : p∈t.black := by simpa [FiniteState.toState] using hp
    have z := Nat.le_trans (within_axis b p) (Nat.le_trans (within a) now)
    omega
  by_cases hi : (R:Int)+1<coord b t.pos
  · exact (avoid ((R:Int)+1) (by omega) (Or.inl ⟨by omega,hi⟩)).elim
  by_cases lo : coord b t.pos< -(R:Int)-1
  · exact (avoid (-(R:Int)-1) (by omega) (Or.inr ⟨lo,by omega⟩)).elim
  omega

theorem radius_bound (rel : run s.toState n=t.toState) :
    radius t≤max (radius s) (extent t.black)+1 := by
  let C := max (radius s) (extent t.black)
  have x := no_skip rel false (R:=C) (by unfold C;omega) (by unfold C;omega)
  have y := no_skip rel true (R:=C) (by unfold C;omega) (by unfold C;omega)
  change radius t≤C+1
  apply radius_le
  intro p hp
  rcases List.mem_cons.mp hp with eq|e
  · rw [eq];simp [coord,norm] at x y ⊢;omega
  have h := within e
  unfold C
  omega

theorem extent_grows (s : FiniteState) (R : Nat) :
    ∃ N, ∀ n≥N, R<extent (s.run n).black := by
  obtain ⟨N,h⟩ := radius_grows s (max (radius s) R + 1)
  refine ⟨N,?_⟩
  intro n hn
  have e := radius_bound (s:=s) (t:=s.run n) (s.toState_run n).symm
  have a := h n hn
  omega

#print axioms extent_rotate
#print axioms radius_bound
#print axioms extent_grows
end LangtonsAnt.Pigment
