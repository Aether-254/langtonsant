import BasinSpliceRoute

/-!
# All first-visit bits of the constructed motion

The offset-four return hits the entrance of this column. From
the second event onward the offset-three return hits the preceding
column's last query. At the inaugural event that site is fresh.
-/
namespace LangtonsAnt.Basin.Splice
open Gap.Punch Ripple.Fibre

variable {m j i r : Nat}

theorem behind (hm : 2≤m) (ht : i<clock m j) :
    (run (seed m) i).pos.1<(j:Int) := by
  induction j with
  | zero => rw [clock] at ht;omega
  | succ j ih =>
    rw [clock] at ht
    by_cases hi : i<clock m j
    · have := ih hi;omega
    obtain ⟨a,rfl⟩ : ∃ a,i=clock m j+a := ⟨i-clock m j,by omega⟩
    have := (pose hm j).west (interval m j).2 (show a<duration m j by omega)
    omega

theorem follows (hm : 2≤m) (he : event m (j+1)=true) : event m j=false := by
  cases h : event m j
  · rfl
  · exact he.symm.trans (next hm h)

theorem preceding (hm : 2≤m) (he : event m j=true) (ht : i<clock m j)
    (hx : (run (seed m) i).pos.1=(j:Int)-1) :
    height m j≤(run (seed m) i).pos.2 := by
  cases j with
  | zero => rw [clock] at ht;omega
  | succ j =>
    have hl := follows hm he
    rw [clock,duration,hl] at ht
    have hi : clock m j≤i := by
      by_cases hi : i<clock m j
      · have := behind hm hi;omega
      omega
    rw [low hl]
    rcases show i=clock m j+0 ∨ i=clock m j+1 by simp at ht;omega with rfl|rfl
    · rw [((pose hm j).trace 0 (by have := interval m j;omega)).1]
      simp [vec,phase];omega
    · rw [((pose hm j).trace 1 (by have := interval m j;omega)).1]
      simp [vec,phase];omega

theorem inner (hi : i<r) (hr : r<6) (he : (phase i).1=(phase r).1) : r=4 := by
  have ht : ∀ u v : Fin 6, u.val<v.val → (phase u.val).1=(phase v.val).1 → v.val=4 :=
    by decide +kernel
  exact ht ⟨i,by omega⟩ ⟨r,hr⟩ hi he

theorem within (hm : 2≤m) (hr : r<duration m j)
    (ht : i<clock m j+r) (hg : clock m j≤i)
    (he : (run (seed m) i).pos=(run (seed m) (clock m j+r)).pos) : r=4 := by
  obtain ⟨a,rfl⟩ : ∃ a,i=clock m j+a := ⟨i-clock m j,by omega⟩
  rw [((pose hm j).trace a (by omega)).1,((pose hm j).trace r hr).1] at he
  apply inner (i:=a) (by omega) (by have := interval m j;omega)
  simpa [vec,Prod.ext_iff] using he

theorem outside (hm : 2≤m) (hr : r<duration m j) (ht : i<clock m j)
    (he : (run (seed m) i).pos=(run (seed m) (clock m j+r)).pos) : r=3 ∧ j≠0 := by
  have hj : j≠0 := by intro e;rw [e,clock] at ht;omega
  refine ⟨?_,hj⟩
  have hi := behind hm ht
  rw [((pose hm j).trace r hr).1] at he
  have ha : r=2 ∨ r=3 := by
    rw [he] at hi
    have hh := (interval m j).2
    rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl <;> simp [vec,phase] at hi ⊢
  rcases ha with rfl|h
  · have hd : event m j=true := by unfold duration at hr;split at hr <;> first | assumption | omega
    have hl := preceding hm hd ht (by rw [he];simp [phase,vec];omega)
    rw [he] at hl;simp [vec,phase] at hl;omega
  · exact h

theorem fresh (hm : 2≤m) (hr : r<duration m j) :
    Fresh (seed m) (clock m j+r) ↔ r≠4 ∧ (r≠3 ∨ j=0) := by
  constructor
  · intro hf
    refine ⟨?_,?_⟩
    · rintro rfl
      apply hf (clock m j+0) (by omega)
      rw [((pose hm j).trace 0 (by omega)).1,((pose hm j).trace 4 hr).1];rfl
    · by_cases h : r=3
      · right
        subst r
        cases j with
        | zero => rfl
        | succ j =>
          have hh := Gap.came (seed m) (i:=clock m (j+1))
            (by rw [clock];have := interval m j;omega)
          rw [(entry hm _).pos,(entry hm _).heading,move,Prod.mk.injEq] at hh
          exfalso
          apply hf (clock m (j+1)-1) (by omega)
          rw [((pose hm _).trace 3 hr).1]
          exact Prod.ext (by simp only [phase,vec];omega) (by simp only [phase,vec];omega)
      · exact Or.inl h
  · rintro ⟨h₁,h₂⟩ i hi he
    by_cases h : i<clock m j
    · obtain ⟨_,_⟩ := outside hm hr h he;omega
    · exact h₁ (within hm hr hi (by omega) he)

end LangtonsAnt.Basin.Splice
