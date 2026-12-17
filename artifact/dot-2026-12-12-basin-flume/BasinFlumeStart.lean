import BasinFlumeNear

/-!
# Earliest contact when neither end was observed in the prefix

The minimality interval includes the two exterior neighbors.
The theorem does not rule out their occurrence at later times.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

structure Start (s : State) (q : Bool) (x r : Int) (m n t : Nat) : Prop where
  strip : Strip s q x r m n
  first : Cove.Low s q x r m t
  early : t<n
  bound : ∀ {i z}, x-1≤z → z≤x+m → Touch s q z (r-z) i → t≤i

theorem Strip.begin (a : Strip s q x r m n) (p : 1≤m)
    (g : ¬observed s q r n (x-1)) (v : ¬observed s q r n (x+m)) :
    ∃ t, Start s q x r m n t := by
  obtain ⟨k,h,u⟩ := a.active x (by omega) (by omega)
  have b : Cove.Low s q x r m k := by
    have := Jetty.point (r:=r) u (by omega)
    unfold Cove.Low;omega
  obtain ⟨t,d,e⟩ := exists_first_nat _ ⟨_,b⟩
  have lo : t≤k := Nat.le_of_not_gt fun q => e k q b
  refine ⟨t,a,d,by omega,?_⟩
  intro i z l r0 f
  apply Nat.le_of_not_gt
  intro il
  by_cases gx : z=x-1
  · exact g ⟨i,by omega,by rwa [←gx]⟩
  by_cases vx : z=x+m
  · exact v ⟨i,by omega,by rwa [←vx]⟩
  apply e _ il
  have := Jetty.point (r:=r) f (by omega)
  unfold Cove.Low
  omega

theorem Start.seen (a : Start s q x r m n t) :
    Touch s q (run s t).pos.1 (r-(run s t).pos.1) t := Delta.touch a.first.2.2 rfl

theorem Start.mark (a : Start s q x r m n t) : Mark s q x (r-x) := by
  have p := a.first
  unfold Cove.Low at p
  have v := (a.strip.shelf.base (x:=(run s t).pos.1) (by omega) (by omega)).mark a.seen
    (by have := a.early;omega)
  cases q <;> simp [Mark,sign] at v ⊢ <;> omega

theorem Start.quiet (a : Start s q x r m n t) (l : x≤z) (h : z≤x+m)
    (p : Touch s q z (r-z+1) i) : t≤i+1 := by
  have hm : Mark s q z (r-z) := by
    have d := a.mark
    cases q <;> simp [Mark,sign] at d ⊢ <;> omega
  have g := a.strip.shelf.post l h hm
  obtain ⟨j,hj,jp⟩ := Pier.Hit.fresh (b:=readColor s i) ⟨p,rfl⟩ g.low.clear
  rcases g.white jp with ⟨v,_⟩ | ⟨_,w⟩
  · have := a.bound (i:=arm q j) (by omega) h v
    cases q <;> simp [arm] at this <;> omega
  unfold West at w
  rw [show r-z+1=r-(z-1) by omega] at w
  have := a.bound (by omega) (by omega) w
  cases q <;> simp [leg] at this <;> omega

theorem Start.prior (a : Start s q x r m n t) (e : Even s q x r m n i) (h : i<t) :
    x+1≤(run s i).pos.1 ∧ (run s i).pos.1≤x+m ∧ rank s q i=r+2 := by
  rcases e.2 with b|b
  · have := a.bound (z:=(run s i).pos.1) (by omega) (by omega) (Delta.touch b.2.2 rfl)
    omega
  exact b

end LangtonsAnt.Basin.Flume
