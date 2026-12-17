import BasinSluiceCredit

/-!
# The upper approach to a peak before the first low

The entering hub is fixed by the axial parity of the initial
pose. A junction of rank r+1 cannot be used before the step
immediately preceding the first low.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

def lead (q : Bool) : Int := if q then 0 else 1

theorem quiet (a : First s q x r m t)
    (o : OddLayer s q x r m i) (f : Fence s q x (x+m) r i)
    (h : i+1<t) : rank s q i=r+3 := by
  rcases o.2.2 with b|b
  · have v : Touch s q (run s i).pos.1 (r-(run s i).pos.1+1) i := by
      unfold rank height at b
      unfold Touch
      rw [show r-(run s i).pos.1+1=sign q (run s i).pos.2 by omega,sign_twice]
    unfold Fence at f
    have := a.quiet (by omega) (by omega) v
    omega
  exact b

theorem incoming (a : First s q x r m t) (e : EvenLayer s q x r m i)
    (l : i<t) : rank s q (i-1)=r+3 ∧ (run s (i-1)).pos.1=(run s i).pos.1+lead q := by
  obtain ⟨u,v⟩ := prev a.link e
  have j := length a.link e
  have d := quiet a u v (by omega)
  refine ⟨d,?_⟩
  have hp := (a.before e l).2.2
  have g := a.mark
  have ha := axisParity_run s i
  change ((run s i).pos.1+(run s i).pos.2+(if Gap.axis s i then 1 else 0))%2=axisParity s at ha
  have hd := Cove.pose s (i-1)
  rw [show i-1+1=i by omega] at hd
  cases q <;> cases h : Gap.axis s i <;>
    simp [Mark,rank,height,sign,h,lead] at g hp d ha hd ⊢ <;> omega

theorem outgoing (a : First s q x r m t) (e : EvenLayer s q x r m i)
    (l : i+2<t) : rank s q (i+1)=r+3 ∧ (run s (i+1)).pos.1=(run s i).pos.1+lead (!q) := by
  obtain ⟨u,v⟩ := neighbor a.link.chain e (Jetty.next _ _ _)
  have d := quiet a u v l
  refine ⟨d,?_⟩
  have hp := (a.before e (by omega)).2.2
  have g := a.mark
  have ha := axisParity_run s i
  change ((run s i).pos.1+(run s i).pos.2+(if Gap.axis s i then 1 else 0))%2=axisParity s at ha
  have hd := Cove.pose s i
  rw [Gap.alternate] at hd
  cases q <;> cases h : Gap.axis s i <;>
    simp [Mark,rank,height,sign,h,lead] at g hp d ha hd ⊢ <;> omega

theorem link (a : First s q x r m t) (e : EvenLayer s q x r m i)
    (p : EvenLayer s q x r m (i+2)) (l : i+2<t) :
    x+2≤(run s (i+1)).pos.1 ∧ (run s (i+1)).pos.1≤x+m ∧ rank s q (i+1)=r+3 := by
  have g := outgoing a e l
  have v := incoming a p l
  rw [show i+2-1=i+1 by omega] at v
  have n := a.before e (by omega)
  have b := a.before p l
  unfold lead at g v
  cases q <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at g v <;> omega

end LangtonsAnt.Basin.Sluice
