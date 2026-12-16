import WakeFork

namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 820000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {t u : Nat}

theorem detour (a : Lamps s) (c : Pale s) (w : ¬Switch s) : Remote s := by
  obtain ⟨p8,b,d⟩ := a.retreat
  cases x : (run s 8).board (-4,0) with
  | true =>
    have u : s.board (-4,0)=true := by rw [b] at x;exact x
    have y : (run s 8).board (-4,-1)=false := by
      rw [b]
      exact (show s.board (-4,-1)=false from Bool.eq_false_iff.mpr
        (fun v => w ⟨u,v⟩))
    have p9 : Pin s 9 (-4,-1) .south := p8.next x
    have p10 : Pin s 10 (-5,-1) .west := p9.next (p8.keep y (by decide))
    exact .west p10 rfl (d.walk p10.atP (by decide))
  | false =>
    have p9 : Pin s 9 (-4,1) .north := p8.next x
    cases y : (run s 9).board (-4,1) with
    | true =>
      have p10 : Pin s 10 (-5,1) .west := p9.next y
      exact .west p10 rfl (d.walk p10.atP (by decide))
    | false =>
      have p10 : Pin s 10 (-3,1) .east := p9.next y
      cases k : (run s 10).board (-3,1) with
      | true => exact high_side a c p9 p10 k
      | false =>
        have p11 : Pin s 11 (-3,0) .south := p10.next k
        have z := a.corners.2.1
        have p12 : Pin s 12 (-4,0) .west :=
          p11.next (p10.keep (p9.keep (p8.keep z (by decide)) (by decide)) (by decide))
        have l : Below s 12 := d.walk p10.atP (by decide)
        exact .side p12 (l.walk p12.atP (by decide))

theorem light (a : High f t r o) (v : profile f.toState t r o 2=2) :
    Lamps (viewed f.toState t r o) ∧ Pale (viewed f.toState t r o) := by
  obtain ⟨n,rfl,e⟩ := fresh a.site a.high
  rw [normalized] at v
  exact ⟨lamps e v,pale e.toArrival⟩

theorem eighteen (z : High f t r o) (v : profile f.toState t r o 2=2)
    (h : Switch (viewed f.toState t r o)) :
    Record f.toState (t+18) r (place r o (1,1)) := by
  have g := z.site.arrival (by have l := z.high;omega)
  obtain ⟨d,q,w⟩ := fast (light z v).1 h (Yard.white g (by decide))
  exact Yard.finish (k:=17) z.site d q w rfl rfl

theorem gaps (z : Span f r t u o p) (v : profile f.toState t r o 2=2) :
    (Switch (viewed f.toState t r o) ∧ u=t+18 ∧ p=place r o (1,1)) ∨
    (¬Switch (viewed f.toState t r o) ∧ t+22≤u) := by
  by_cases h : Switch (viewed f.toState t r o)
  · exact .inl ⟨h,Tack.unique z.last (eighteen z.first v h)
      (by rw [z.rise,Bight.shifted];rfl)⟩
  obtain ⟨a,c⟩ := light z.first v
  exact .inr ⟨h,Remote.bound z (detour a c h)⟩

#print axioms detour
#print axioms light
#print axioms eighteen
#print axioms gaps
end LangtonsAnt.Pigment.Wake
