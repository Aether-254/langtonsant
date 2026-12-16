import JibLine

/-!
# The q₂=2 pivot must have been touched at step 14

The strictly negative height at indices 1 through 11 and
the mod-four return clock leave exactly one possible credit.
At time ten the westward detour is therefore forced.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem early (a : Wake.Lamps s) (z : Spar.Anchor s 22) :
    (run s 14).pos=(run s 22).pos ∧ weight (run s 14).pos=0 := by
  obtain ⟨i,b,h⟩ := z.hit
  have c := Mast.equal h
  have w : weight (run s i).pos=0 := by rw [h,z.level]
  have j : i=14 := by
    by_cases u : i<12
    · have x := Mast.fresh12 a i (by omega) u;omega
    omega
  rw [←j]
  exact ⟨h,w⟩

theorem low (w : weight (run s 14).pos=0) (x : Pin s k q d)
    (a : k≤14) (b : weight q+14<(k:Int)) : False := by
  have v := rising (run s k) (14-k)
  rw [←run_add,show k+(14-k)=14 by omega,x.atP,w] at v
  omega

theorem detour (a : Wake.Lamps s) (c : Wake.Pale s) (w : ¬Wake.Switch s)
    (v : weight (run s 14).pos=0) : Pin s 10 (-5,1) .west := by
  obtain ⟨p8,b,_⟩ := a.retreat
  cases x : (run s 8).board (-4,0) with
  | true =>
    have u : s.board (-4,0)=true := by rw [b] at x;exact x
    have y : (run s 8).board (-4,-1)=false := by
      rw [b]
      exact (show s.board (-4,-1)=false from Bool.eq_false_iff.mpr
        (fun v => w ⟨u,v⟩))
    have p9 : Pin s 9 (-4,-1) .south := p8.next x
    have p10 : Pin s 10 (-5,-1) .west := p9.next (p8.keep y (by decide))
    exact False.elim (low v p10 (by decide) (by decide))
  | false =>
    have p9 : Pin s 9 (-4,1) .north := p8.next x
    cases y : (run s 9).board (-4,1) with
    | true =>
      have p10 : Pin s 10 (-5,1) .west := p9.next y
      exact p10
    | false =>
      have p10 : Pin s 10 (-3,1) .east := p9.next y
      cases k : (run s 10).board (-3,1) with
      | true =>
        have x : (run s 8).board (-3,2)=false := by rw [b];exact c.x
        have y : (run s 8).board (-2,2)=false := by rw [b];exact c.y
        have z : (run s 8).board (-2,1)=false := by rw [b];exact c.z
        have p11 : Pin s 11 (-3,2) .north := p10.next k
        have c11 : (run s 11).board (-3,2)=false :=
          p10.keep (p9.keep (p8.keep x (by decide)) (by decide)) (by decide)
        have p12 : Pin s 12 (-2,2) .east := p11.next c11
        have p13 : Pin s 13 (-2,1) .south :=
          p12.next (p11.keep (p10.keep (p9.keep (p8.keep y (by decide)) (by decide))
            (by decide)) (by decide))
        have p14 : Pin s 14 (-3,1) .west :=
          p13.next (p12.keep (p11.keep (p10.keep (p9.keep (p8.keep z (by decide)) (by decide))
            (by decide)) (by decide)) (by decide))
        rw [p14.atP] at v;exact absurd v (by decide)
      | false =>
        have p11 : Pin s 11 (-3,0) .south := p10.next k
        have z := a.corners.2.1
        have p12 : Pin s 12 (-4,0) .west :=
          p11.next (p10.keep (p9.keep (p8.keep z (by decide)) (by decide)) (by decide))
        exact False.elim (low v p12 (by decide) (by decide))

#print axioms early
#print axioms low
#print axioms detour
end LangtonsAnt.Pigment.Jib
