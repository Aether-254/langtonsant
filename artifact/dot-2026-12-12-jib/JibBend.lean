import JibLine

/-!
# Central pivot after the long sweep

When the first record has q₂=3, an exact gap 24 requires
q₃=2. The only contacts before the pivot are the origin and
(−1,1); the former prevents SILL at the second record.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem bend (a : Sweep s) (x : s.board (-3,1)=true) (w : s.board (-3,0)=false)
    (z : Spar.Anchor s 22) : Shelf s (-1) := by
  have y : Pin s 22 (-1,1) .east := z.center (Tern.mark a) (by decide) (by decide)
  obtain ⟨h,b⟩ := Yard.corner a
  have q : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=false := by rw [b];exact w
  have p : Pin s 15 (-3,0) .south := h.next q
  have r : Pin s 16 (-4,0) .west := p.next (h.keep u (by decide))
  have c : (run s 16).board (-2,1)=false :=
    p.keep (h.keep (Yard.corners a).2.1 (by decide)) (by decide)
  refine ⟨y.atP,?_⟩
  intro i l g
  by_cases e : 16≤i
  · have v := clear (a:=-1) r (by decide) (by decide) y c e l;omega
  by_cases f : i=0
  · rw [f,a.zero.atP];exact .inl rfl
  by_cases m : i<6
  · have d := Rudder.six a.toFour i (by omega) m;omega
  by_cases n : i=6
  · rw [n,a.rhythm.at6];exact .inr rfl
  have d := Rudder.twelve a x (i-6) (by omega) (by omega)
  rw [←run_add,show 6+(i-6)=i by omega] at d
  omega

theorem central (z : Span f r t u o p) (l : u=t+24)
    (h : profile f.toState t r o 2=3) :
    profile f.toState t r o 3=2 ∧ Shelf (viewed f.toState t r o) (-1) := by
  have d : profile f.toState t r o 3=2 := by
    rcases Rudder.gaps z h with ⟨_,b⟩|⟨_,b⟩|⟨b,_⟩ <;> omega
  refine ⟨d,?_⟩
  have b := (Spar.anchor (j:=22) z l).1
  obtain ⟨n,rfl,e⟩ := fresh z.first.site z.first.high
  rw [normalized] at h d
  rcases Yard.receipt e h with ⟨y,_⟩|⟨y,_⟩|⟨_,x,w⟩
  · omega
  · omega
  exact bend (Tack.long e h) x w b

#print axioms bend
#print axioms central
end LangtonsAnt.Pigment.Jib
