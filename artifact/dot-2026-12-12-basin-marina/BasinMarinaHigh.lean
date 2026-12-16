import BasinMarinaEdge

/-!
# End credit without an absent outer contact

At the entering end of any occupied interval of length at least
two, the inner neighbor exists. If the outer one also occurs,
the three-contact wedge supplies the third high visit. Otherwise
the first-exit square supplies it. No assumption on the other
end of the interval is used.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x r y : Int} {m : Nat}

theorem neighbors (u : Tip s q x y) (a : At s q (x-1) (y+1)) (b : At s q (x+1) (y-1)) :
    Thrice s q (x+1) (y+1) := by
  rw [show y+1=y-1+2 by omega]
  apply Pier.triple u.east
  · rw [show x+1-1=x by omega,show y-1+1=y by omega];exact u.up
  · exact b
  · rw [show x+1-1=x by omega,show y-1+1=y by omega];exact u.low
  rw [show x+1-2=x-1 by omega,show y-1+2=y+1 by omega];exact a

theorem Run.left (a : Run s false x r m) (h : 2≤m) :
    Row s false (x+1) (r+2) 1 3 := by
  have u := a.tip (t:=x) (by omega) (by omega)
  apply Jetty.three (y:=r-x+1) _ (by omega)
  by_cases w : At s false (x-1) (r-x+1)
  · apply neighbors u w
    rw [show r-x-1=r-(x+1) by omega]
    exact a.active _ (by omega) (by omega)
  exact u.three w

theorem Run.right (a : Run s true x r m) (h : 2≤m) :
    Row s true (x+m) (r+2) 1 3 := by
  let t := x+m-1
  have he : t+1=x+m := by unfold t;omega
  have u := a.tip (t:=t) (by omega) (by omega)
  rw [←he]
  apply Jetty.three (y:=r-t+1) _ (by omega)
  by_cases w : At s true (t+1) (r-t-1)
  · apply neighbors u _ w
    rw [show r-t+1=r-(t-1) by omega]
    exact a.active _ (by omega) (by omega)
  exact u.three w

theorem Run.high (a : Run s q x r m) (h : 2≤m) :
    Row s q (x+1) (r+2) m (3*m-1) := by
  have b : Row s q (x+2) (r+2) (m-2) (3*(m-2)) := by
    apply Row.repeat
    intro t l u
    exact Jetty.three (a.chain.three (t:=t) (by omega) (by omega)) (by omega)
  cases q
  · have c : Row s false (x+(m-2+2 : Nat)) (r+2) 1 2 := by
      rw [show x+(m-2+2 : Nat)=x+(m-1 : Nat)+1 by omega]
      exact Jetty.two (a.chain.pair (t:=x+(m-1 : Nat)) (by omega) (by omega)).2.2 (by omega)
    have p := stitch (a.left h) b c
    rwa [show m-2+2=m by omega,show 3+3*(m-2)+2=3*m-1 by omega] at p
  have c : Row s true (x+(m-2+2 : Nat)) (r+2) 1 3 := by
    rw [show m-2+2=m by omega];exact a.right h
  have l : Row s true (x+1) (r+2) 1 2 :=
    Jetty.two (a.chain.pair (t:=x+1) (by omega) (by omega)).2.1 (by omega)
  have p := stitch l b c
  rwa [show m-2+2=m by omega,show 2+3*(m-2)+3=3*m-1 by omega] at p

end LangtonsAnt.Basin.Marina
