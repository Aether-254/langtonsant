import BasinFlumeStart

/-!
# Two earlier queries at the same peak

A virgin exit junction after the earliest low forces black
on entry at the peak two ticks before it. Find the white
predecessor at that same peak strictly earlier.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

theorem Start.exit (a : Start s q x r m n (k+2)) (l : x≤z) (h : z<x+m)
    (u : Turn s q z (r-z) (k+2)) :
    ∀ j, (run s j).pos=(run s (k+3)).pos → k+3≤j := by
  intro j hj
  have low := u.low
  have up := u.up.here
  have east := u.east.here
  have early : k+2≤j+1 := by
    cases q
    · exact a.quiet l (by omega) (hj.trans up)
    apply a.quiet (z:=z+1) (by omega) (by omega)
    rw [show r-(z+1)+1=r-z-1+1 by omega]
    exact hj.trans east
  apply Nat.le_of_not_gt
  intro lt
  have re : j=k+1 ∨ j=k+2 := by omega
  rcases re with rfl|rfl <;> cases q <;>
    simp [Touch,leg,arm,sign,Prod.ext_iff] at low up east hj <;> omega

theorem Start.lift (a : Start s q x r m n (k+2)) :
    ∃ i, i<k ∧ EvenLayer s q x r m i ∧ EvenLayer s q x r m k ∧
      (run s i).pos=(run s k).pos := by
  let z := (run s (k+2)).pos.1
  have l : x≤z := a.first.1
  have h : z<x+m := a.first.2.1
  have v := (a.strip.shelf.joints l h a.seen a.early).2
  have u := a.strip.shelf.turn l h a.seen a.early
  have p := u.corner
  rw [Nat.add_sub_cancel] at p
  have hs := v.low.side
  have hu : readColor s (k+1)=false := by cases q;exact u.east.color;exact u.up.color
  have hb := Buoy.prior (p.pos hs) hu u.mid (a.exit l h u)
  have hp : Pier.Hit s q (z+1) (r-z) k true := ⟨p,hb⟩
  obtain ⟨i,hi,hr⟩ := hp.fresh v.low.clear
  have ne := hr.diff hp
  have eq : (run s i).pos=(run s k).pos := Eq.trans hr.here (Eq.symm p)
  have e : EvenLayer s q x r m k := by
    right
    unfold rank height
    unfold Touch at p
    simp only [p,sign_twice]
    omega
  refine ⟨i,by omega,?_,e,eq⟩
  unfold EvenLayer rank at e ⊢
  rwa [eq]

theorem Start.twins (a : Start s q x r m n t) :
    ∃ i j, i<j ∧ j<t ∧ Even s q x r m n i ∧ Even s q x r m n j ∧
      (run s i).pos=(run s j).pos := by
  have u := a.strip.shelf.turn a.first.1 a.first.2.1 a.seen a.early
  have := u.time
  obtain ⟨k,rfl⟩ : ∃ k,t=k+2 := ⟨t-2,by omega⟩
  obtain ⟨i,h,p,v,e⟩ := a.lift
  have := a.early
  exact ⟨i,k,h,by omega,⟨by omega,p⟩,⟨by omega,v⟩,e⟩

end LangtonsAnt.Basin.Flume
