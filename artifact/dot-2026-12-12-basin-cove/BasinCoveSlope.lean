import BasinCoveFirst

/-!
# Motion in the unbroken high row is strictly directed

Before a maximal run's first low, a two-step link between high
sites cannot use a junction. It must go outward to rank r+3.
The fixed entrance-axis phase determines the order of the two
moves, hence strict decrease in the signed abscissa.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy

variable {s : State} {q : Bool} {x r : Int} {i m t : Nat}

theorem pose (s : State) (i : Nat) :
    (Gap.axis s (i+1)=true → (run s (i+1)).pos.2=(run s i).pos.2) ∧
    (Gap.axis s (i+1)=false → (run s (i+1)).pos.1=(run s i).pos.1) := by
  have hp : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  unfold Gap.axis
  rw [hp]
  cases (run s (i+1)).dir <;> simp [Direction.horizontal,move]

theorem directed (a : Mark s q x (r-x)) (u : rank s q i=r+2)
    (v : rank s q (i+1)=r+3) (w : rank s q (i+2)=r+2) :
    sign q (run s (i+2)).pos.1 < sign q (run s i).pos.1 := by
  have ha := axisParity_run s i
  change ((run s i).pos.1+(run s i).pos.2+(if Gap.axis s i then 1 else 0))%2=axisParity s at ha
  have hb := Gap.alternate s i
  have hc := Gap.alternate s (i+1)
  have hd := pose s i
  have he := pose s (i+1)
  cases q <;> cases h : Gap.axis s i <;>
    simp [Mark,rank,height,sign,h] at a u v w ha hb ⊢ <;>
    rw [hb] at hd hc <;> rw [hc] at he <;>
    simp at hd he <;> omega

theorem First.step (a : First s q x r m t) (l : i+2<t)
    (e : EvenLayer s q x r m i) (f : EvenLayer s q x r m (i+2)) :
    sign q (run s (i+2)).pos.1 < sign q (run s i).pos.1 := by
  have hi := a.before e (by omega)
  have hj := a.before f l
  apply directed a.mark hi.2.2 _ hj.2.2
  have ⟨u,v⟩ := Quay.neighbor a.link.chain e (Jetty.next _ _ _)
  rcases u.2.2 with h|h
  · obtain ⟨z,y,hz,hy,_⟩ := at_time s q (i+1)
    have hit : Touch s q z (r-z+1) (i+1) := by
      rw [hz]
      unfold rank height at h
      unfold Touch
      rw [show r-(run s (i+1)).pos.1+1=sign q (run s (i+1)).pos.2 by omega,sign_twice]
    unfold Quay.Fence at v
    have := a.quiet (by omega) (by omega) hit
    omega
  exact h

end LangtonsAnt.Basin.Cove
