import BasinGridHot

/-!
# Recurrent corners and bounded columns

This argument works on arbitrary backgrounds. It concerns recurrent
sites, not merely positions reached once or ever after a given time.
-/
namespace LangtonsAnt.Basin.Grid

def Tower (s : State) (x : Int) := ∀ y : Int, ∃ z, y<z ∧ Hot s (x,z)

def Crown (s : State) (x y : Int) := Hot s (x,y) ∧ ∀ z, Hot s (x,z) → z≤y

def Ridge (s : State) := ∃ y : Int, ∀ x, Crown s x y

variable {s : State} {p : Point} {x y z : Int}

theorem Hot.adjacent_higher (r : Hot s p) (q : Bool) :
    ∃ u, Hot s u ∧ u∈adjacent p ∧ height q p<height q u := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) (adjacent p)
  have safe (i) (hi : N≤i) (he : (run s i).pos∈adjacent p) :
      height q (run s i).pos≤height q p := by
    apply Int.le_of_not_gt
    intro hh
    exact hn ⟨_,hN i hi he,he,hh⟩
  obtain ⟨m,_,hm⟩ := r 0
  let choose := fun h : Bool => if q then h else !h
  apply recurrent_not_fixed_color s p r (N+1) (choose (run s m).dir.horizontal)
  intro i hi hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  have hin : move (run s k).pos (run s (k+1)).dir=p := hp
  have hout : (run s (k+1+1)).pos=
      move p (turn ((run s (k+1)).board p) (run s (k+1)).dir) := by
    change move (run s (k+1)).pos _=_
    rw [hp]
  have ha := safe k (by omega) (neighbors _ _ _ (.inl hin))
  have hb := safe (k+1+1) (by omega) (neighbors _ _ _ (.inr hout.symm))
  rw [hout] at hb
  have hc := color hin ha hb
  have hax := same_cell_same_axis s (hp.trans hm.symm)
  exact hc.trans (congrArg choose hax)

theorem hot_rotate (r : Direction) :
    Hot (rotateState r s) (rotatePoint r p) ↔ Hot s p := by
  constructor
  · intro hh N
    obtain ⟨n,hn,he⟩ := hh N
    dsimp only at he
    rw [rotate_run] at he
    have hh' := congrArg (rotatePoint (inverseRotation r))
      (show rotatePoint r (run s n).pos=rotatePoint r p from he)
    exact ⟨n,hn,by simpa only [rotatePoint_inverse] using hh'⟩
  · intro hh N
    obtain ⟨n,hn,he⟩ := hh N
    exact ⟨n,hn,by dsimp only;rw [rotate_run];exact congrArg (rotatePoint r) he⟩

theorem Hot.northeast (h : Hot s (x,y)) : Hot s (x+1,y) ∨ Hot s (x,y+1) := by
  obtain ⟨u,hu,hm,hh⟩ := h.adjacent_higher false
  simp only [adjacent,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact .inr hu
  · exact .inl hu
  · simp [height,move,sign] at hh;omega
  · simp [height,move,sign] at hh;omega

theorem Hot.northwest (h : Hot s (x,y)) : Hot s (x-1,y) ∨ Hot s (x,y+1) := by
  have hi : Hot (rotateState .east s) (y,-x) := (hot_rotate .east).mpr h
  rcases hi.northeast with he|hn
  · exact .inr ((hot_rotate .east).mp he)
  · left
    apply (hot_rotate .east).mp
    rw [show rotatePoint .east (x-1,y)=(y,-x+1) by simp [rotatePoint];omega]
    exact hn

theorem Crown.right (h : Crown s x y) : Hot s (x+1,y) :=
  h.1.northeast.resolve_right fun hn => by have := h.2 _ hn;omega

theorem Crown.left (h : Crown s x y) : Hot s (x-1,y) :=
  h.1.northwest.resolve_right fun hn => by have := h.2 _ hn;omega

theorem Hot.crown (h : Hot s (x,y)) (ht : ¬Tower s x) : ∃ z, Crown s x z ∧ y≤z := by
  have bound : ∃ z, ∀ v, Hot s (x,v) → v≤z := by
    simp only [Tower,Classical.not_forall,not_exists,not_and] at ht
    obtain ⟨z,hz⟩ := ht
    exact ⟨z,fun v hv => Int.le_of_not_gt (fun h => hz _ h hv)⟩
  obtain ⟨z,hz⟩ := bound
  let P := fun n : Nat => Hot s (x,z-n)
  have he : ∃ n, P n := by
    have := hz _ h
    refine ⟨(z-y).toNat,?_⟩
    unfold P
    rw [show z-(z-y).toNat=y by omega]
    exact h
  obtain ⟨n,hn,hmin⟩ := exists_first_nat P he
  have hh (v) (hv : Hot s (x,v)) : v≤z-n := by
    have := hz _ hv
    apply Int.le_of_not_gt
    intro he
    apply hmin (z-v).toNat (by omega)
    unfold P
    rw [show z-(z-v).toNat=v by omega]
    exact hv
  exact ⟨z-n,⟨hn,hh⟩,hh _ h⟩

end LangtonsAnt.Basin.Grid
