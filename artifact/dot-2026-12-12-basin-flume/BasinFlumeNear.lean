import BasinFlumeHigh

/-!
# One collar tick, and a spare when either end was cropped

All even times have both odd neighbors before n+3, and the
west margin rules out time zero. An observed contact just beyond
an endpoint yields another odd event not adjacent to this run.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

def Odd (s : State) (q : Bool) (x r : Int) (m n i : Nat) :=
  i<n+3 ∧ OddLayer s q x r m i ∧ Fence s q x (x+m) r i

theorem Strip.pos (a : Strip s q x r m n) (p : Even s q x r m n i) : 0<i := by
  apply Nat.pos_of_ne_zero
  intro e
  subst i
  have b := p.2
  unfold EvenLayer at b
  rw [run_zero] at b
  have := a.shelf.start
  omega

theorem Strip.adjacent (a : Strip s q x r m n) (p : Even s q x r m n i)
    (d : Next s q i j) (u : j<n+3) : Odd s q x r m n j := by
  have w : rank s q j≠r-1 := by
    intro h
    have b := p.2
    unfold EvenLayer at b
    unfold Next at d
    apply a.shelf.avoid (run s j).pos.1 (by omega) (by omega) j u
    unfold Touch
    unfold rank height at h
    rw [show r-(run s j).pos.1-1=sign q (run s j).pos.2 by omega,sign_twice]
  have b := p.2
  unfold EvenLayer at b
  unfold Next at d
  unfold Odd OddLayer Fence
  omega

theorem Strip.before (a : Strip s q x r m n) (p : Even s q x r m n i) :
    Odd s q x r m n (i-1) := by
  have h := a.pos p
  have d := (Jetty.next s q (i-1)).symm
  rw [show i-1+1=i by omega] at d
  exact a.adjacent p d (by have := p.1;omega)

theorem Strip.after (a : Strip s q x r m n) (p : Even s q x r m n i) :
    Odd s q x r m n (i+1) := a.adjacent p (Jetty.next _ _ _) (by have := p.1;omega)

theorem Shelf.west (a : Shelf s q x (x+m) r n) (g : observed s q r n (x-1)) :
    ∃ i, i<n+3 ∧ Cove.Spare s q x r m i := by
  obtain ⟨j,t,p⟩ := g
  have b := a.base (x:=x-1) (by omega) (by omega)
  have h := p.pos b.side
  have hm := b.mark p (by omega)
  obtain ⟨d,_⟩ := b.arms p (by omega)
  rw [show r-(x-1)=r-x+1 by omega] at p hm d
  rw [show x-1+1=x by omega] at d
  have v := a.post (x:=x) (by omega) (by omega) (Pier.shift.mp hm)
  have w : West s q x (r-x) (arm q j) := by
    unfold West
    rw [show leg q (arm q j)=j by cases q <;> simp [leg,arm] <;> omega]
    exact p
  have j1 : arm q j≤n := by cases q <;> simp [arm] <;> omega
  rcases v.white ⟨d,v.localWhite d j1 (.inr w)⟩ with ⟨_,f⟩|⟨k,_⟩
  · exact False.elim (w.no_right f)
  refine ⟨arm q j,by omega,Cove.spare d (by omega) (by omega) ?_ ?_⟩
  · unfold North Touch at k
    unfold EvenLayer rank height
    simp only [k,sign_twice]
    omega
  unfold West Touch at w
  unfold EvenLayer rank height
  simp only [w,sign_twice]
  omega

theorem Shelf.east (a : Shelf s q x (x+m) r n) (g : observed s q r n (x+m)) :
    ∃ i, i<n+3 ∧ Cove.Spare s q x r m i := by
  obtain ⟨j,t,p⟩ := g
  have b := a.base (x:=x+m) (by omega) (by omega)
  have h := p.pos b.side
  obtain ⟨_,d⟩ := b.arms p (by omega)
  have v := a.post (x:=x+m) (by omega) (by omega) (b.mark p (by omega))
  have w : South s q (x+m) (r-(x+m)) (leg q j) := by
    unfold South
    rw [show arm q (leg q j)=j by cases q <;> simp [leg,arm] <;> omega]
    exact p
  have j1 : leg q j≤n := by cases q <;> simp [leg] <;> omega
  rcases v.white ⟨d,v.localWhite d j1 (.inl w)⟩ with ⟨_,f⟩|⟨k,_⟩
  · refine ⟨leg q j,by omega,Cove.spare d (by omega) (by omega) ?_ ?_⟩
    · unfold South Touch at w
      unfold EvenLayer rank height
      simp only [w,sign_twice]
      omega
    unfold Right Touch at f
    unfold EvenLayer rank height
    simp only [f,sign_twice]
    omega
  exact False.elim (w.no_north k)

end LangtonsAnt.Basin.Flume
