import TraceHull

/-!
# Fresh contour singleton marks

Inside a trace the northeast-most sites are stricter than arbitrary
changed sites. A fresh one which is neither endpoint has a unique
horizontal arrival; it is still black at the endpoint. The southwest
version follows by a half turn.
-/
namespace LangtonsAnt.Palette
open TraceHull
set_option maxHeartbeats 0

variable {s : State} {p : Point} {i N : Nat}

structure Single (s : State) (N : Nat) (p : Point) : Prop where
  before : s.board p=false
  after : (run s N).board p=true
  phase : (weight p+1)%2=axisParity s
  visit : ∃ k, 0<k ∧ k<N ∧ (run s k).pos=p ∧
    ∀ j≤N, (run s j).pos=p → j=k

private theorem edge_height (h : Peak s N p) {j : Nat} (hj : j≤N) {d : Direction}
    (e : move p d=(run s j).pos ∨ move (run s j).pos d=p) :
    weight (run s j).pos≤weight p := by
  by_cases r : weight (run s j).pos≤weight p
  · exact r
  apply h j hj <;>
    rcases e with e|e <;>
    have hx := congrArg Prod.fst e <;>
    have hy := congrArg Prod.snd e <;>
    cases d <;> simp only [move,weight] at hx hy r <;> omega

theorem peak_single (hi : i≤N) (hp : (run s i).pos=p) (peak : Peak s N p)
    (west : s.pos≠p) (east : (run s N).pos≠p) (fresh : s.board p=false) :
    Single s N p := by
  have lt : i<N := by
    by_cases h : i=N
    · subst i;contradiction
    omega
  let c := !(run s i).dir.horizontal
  have fixed : ∀ j<N, (run s j).pos=p → (run s j).board p=c := by
    intro j hj e
    cases j with
    | zero => exact (west e).elim
    | succ j =>
      have prev : move (run s j).pos (run s (j+1)).dir=p := e
      have next : move p (turn ((run s (j+1)).board p) (run s (j+1)).dir)=
          (run s (j+1+1)).pos := by rw [←e];rfl
      have post : weight (move p (turn ((run s (j+1)).board p) (run s (j+1)).dir))≤weight p := by
        rw [next]
        exact edge_height peak (by omega) (Or.inl next)
      have eq := same_cell_same_axis s (e.trans hp.symm)
      exact (corner_color prev (edge_height peak (by omega) (Or.inr prev)) post).trans
        (congrArg Bool.not eq)
  rcases fixed_read s N p c fixed with h|⟨hv,hc,k,hk,he,hu⟩
  · exact (h i lt hp).elim
  have cf := hv.symm.trans fresh
  have hor : (run s i).dir.horizontal=true := by
    cases e : (run s i).dir.horizontal
    · unfold c at cf
      rw [e] at cf
      contradiction
    · rfl
  refine ⟨fresh,by rw [hc,cf];rfl,?_,k,?_,hk,he,?_⟩
  · rw [←axisParity_run s i]
    simp [axisParity,hp,hor]
  · cases k with
    | zero => exact (west he).elim
    | succ => omega
  · intro j hj e
    by_cases last : j=N
    · subst j;contradiction
    exact (hu j (by omega) e).symm

/-- Retain the actual extremality witness before extracting the mark. -/
theorem find_peak (s : State) (N i : Nat) (hi : i≤N) :
    ∃ j≤N, (run s i).pos.1≤(run s j).pos.1 ∧ (run s i).pos.2≤(run s j).pos.2 ∧
      Peak s N (run s j).pos := by
  let xs := (List.range (N+1)).filter fun j =>
    decide ((run s i).pos.1≤(run s j).pos.1 ∧ (run s i).pos.2≤(run s j).pos.2)
  let f := fun j => weight (run s j).pos
  have mem (j : Nat) : j∈xs ↔ j≤N ∧ (run s i).pos.1≤(run s j).pos.1 ∧
      (run s i).pos.2≤(run s j).pos.2 := by simp [xs,Nat.lt_succ_iff]
  have ne : xs.map f ≠ [] := List.ne_nil_of_mem
    (List.mem_map.mpr ⟨i,(mem i).mpr ⟨hi,by omega,by omega⟩,rfl⟩)
  obtain ⟨j,hj,hm⟩ := List.mem_map.mp (List.max_mem ne)
  obtain ⟨t,x,y⟩ := (mem j).mp hj
  refine ⟨j,t,x,y,?_⟩
  intro k hk hx hy
  have h := List.le_max_of_mem (l:=xs.map f) (a:=f k)
    (List.mem_map.mpr ⟨k,(mem k).mpr ⟨hk,by omega,by omega⟩,rfl⟩)
  change f k≤f j
  rw [hm]
  exact h

theorem Single.back (h : Single (rotateState .south s) N p) :
    Single s N (rotatePoint .south p) := by
  obtain ⟨w,b,a,k,hk,t,e,u⟩ := h
  rw [rotate_run] at b e
  refine ⟨w,b,?_,k,hk,t,?_,?_⟩
  · unfold axisParity at a ⊢
    cases hd : s.dir <;>
      simp [hd,weight,rotateState,rotatePoint,rotateDir,Direction.right,
        Direction.horizontal] at a ⊢ <;> omega
  · rw [←e]
    simp [rotateState,rotatePoint]
  · intro j hj he
    apply u j hj
    rw [rotate_run]
    simp [rotateState,he,rotatePoint]

#print axioms peak_single
#print axioms find_peak
#print axioms Single.back
end LangtonsAnt.Palette
