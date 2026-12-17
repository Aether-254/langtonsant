import BasinHeadgateCharge

/-!
# Two free white approaches to one hub force three free visits

The intervening black read is on exactly that physical hub.
All queries at this hub are free by the three-exit overload.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

theorem white (g : First s q x r m t) (u : Cell s q x r m i)
    (v : Bonus s q x r m i) (p : EvenLayer s q x r m (i+1)) : readColor s i=false := by
  have h := Sluice.legs g u
  have d := Sluice.positive g.link u
  cases e : readColor s i
  · rfl
  rw [e] at h
  exact False.elim (v.2.2 (i-1) (h.mpr p) (by omega))

theorem packed (a : Tip s q z (r-z)) (b : NextLow q z w)
    (g : First s q x r m t)
    (l : x≤z) (u : z<x+m) (lw : x≤w) (uw : w<x+m)
    (d : Demand s q r z) (v : Tied s q r w 3) (f : ¬Heavy s q w (r-w)) :
    Pay s q x r m z 3 := by
  have cells : ∀ i, Hub s q r z i → Cell s q x r m i :=
    fun _ h => internal h b l u lw uw
  have ev (i : Nat) (h : Hub s q r z i) := every a b cells v f h
  have peak (n) (p : Touch s q (z+1) (r-z+1) n) : EvenLayer s q x r m n := by
    right
    unfold rank height
    unfold Touch at p
    simp only [p,sign_twice]
    omega
  obtain ⟨i,j,e,h,y,p,q'⟩ := d
  have wi := white g (cells _ h) (ev _ h) (peak _ p)
  have wj := white g (cells _ y) (ev _ y) (peak _ q')
  have eq := Sluice.location (h.2.trans y.2.symm) (h.1.trans y.1.symm)
  obtain ⟨k,l0,l1,t,_⟩ := Sluice.between wi wj eq e
  have r0 : Hub s q r z k := by unfold Hub rank at h ⊢;rwa [t]
  refine ⟨[i,k,j],by simp;omega,rfl,?_⟩
  intro n b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl
  · exact ⟨ev _ h,h⟩
  · exact ⟨ev _ r0,r0⟩
  exact ⟨ev _ y,y⟩

theorem merge (a : Pay s q x r m z 3) (b : Pay s q x r m w 1) (e : z≠w) :
    Credit 4 (Bonus s q x r m) := by
  apply Credit.join a b (fun _ p => p.1) (fun _ p => p.1)
  intro i h g
  have := h.2.1
  have := g.2.1
  omega

theorem two (a : Levee.Load s q w (r-w) q) : Tied s q r w 2 := by
  obtain ⟨i,j,h,p,t⟩ := a
  refine ⟨[i,j],by simp [h],rfl,?_⟩
  intro n w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl
  · exact p
  exact t

end LangtonsAnt.Basin.Headgate
